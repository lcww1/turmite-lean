# Phase II closure — manuscript correspondence

This supersedes the coverage assessment of the immutable A–C2 closure documents for D1–D4b only; it does not rewrite them. Source text is the corrected half-edge body of MECHANISM §§12gj–12gn and the directly relevant referee3/4 material. Titles still marked version 1 do not override the corrected body. No manuscript is edited.

**Status vocabulary:** fully kernel verified means the stated typed mathematical content is accepted; verified under explicit conditions records h and/or outside agreement or a narrower interpretation; paper-derived only is not a new Lean theorem; unformalised has no claimed formal bridge; disproved by verified counterexample names an actual accepted negative theorem; ambiguous/misworded calls for wording review. Every formal claim below retains its exact printed hypotheses. Referee proofs and simulation figures are external evidence, not kernel proofs.

The source hash/line register is in [reference_manifest.json](phase2_closure_evidence/reference_manifest.json). Live protected files are cited by exact section/line ranges; they are not archive compilation dependencies. Exact source locations and types are also in [principal_declaration_index.json](phase2_closure_evidence/principal_declaration_index.json) and the machine-readable [claim register](phase2_closure_evidence/mathematical_claim_register.json).

## Claim map

| Claim | Source / concise content | Classification / domain | Exact Lean declarations | Correction or remaining obligation |
|---|---|---|---|---|
| C01 | MECHANISM §12gj v2 §0, 17613–17629; §12gm §0, 17841–17849 — 4M cell-side ports and 2M surviving S-edge labels, retaining empty segments | **verified under explicit conditions**; general Truchet geometry | [TurmiteLean.ExchangedCells.port_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/ExchangedCells.lean:33)<br>[TurmiteLean.Phase2.intervalEntryBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:138)<br>[TurmiteLean.Phase2.entry_port_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:203)<br>[TurmiteLean.Phase2.exit_port_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:208)<br>[TurmiteLean.SegmentExtraction.segment_edge_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/GeometricSkeleton.lean:74) | Assume eventual return h. Midpoint-only ports are superseded; label an empty interval by its two distinct cell-side endpoints. |
| C02 | THEOREM Step 2, 114–127; MECHANISM §12gj §0 — The mathematical closure premise supplies finite extracted segments | **verified under explicit conditions**; general Truchet geometry | [TurmiteLean.SegmentExtraction.finite_affected_implies_termination](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/SegmentExtraction.lean:23)<br>[TurmiteLean.GeometricExamples.uniform_not_terminates](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/GeometricExamples.lean:187) | Finite old affected components imply h. Finite rotor support or LLRR dynamics implying h is not formalised; the uniform example is not a counterexample to a finite-support theorem. |
| C03 | MECHANISM §12gm §0, 17841–17849; referee4 blind Lemma 0, 16–44 — Checkerboard entry/exit classes and geometric matching flips | **fully kernel verified**; general Truchet geometry | [TurmiteLean.TruchetOrientation.cross_entry](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/TruchetOrientation.lean:11)<br>[TurmiteLean.TruchetOrientation.internal_entry](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/TruchetOrientation.lean:18)<br>[TurmiteLean.TruchetOrientation.segment_entry](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/TruchetOrientation.lean:33)<br>[TurmiteLean.Phase2.old_pairing_flip](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:40)<br>[TurmiteLean.Phase2.physical_pairing_table](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitch.lean:27) | Entries are N/S on even cells, E/W on odd cells. Boundary sides are not arrival headings. S and each physical current R reverse the flag. |
| C04 | MECHANISM §12gm answer, 17945–17949; referee4 blind P1(e), 87–103 — Canonical entry-end identification of an unoriented segment | **fully kernel verified**; general Truchet geometry | [TurmiteLean.Phase2.normalize_segment](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:98)<br>[TurmiteLean.Phase2.intervalEntryBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:138)<br>[TurmiteLean.Phase2.interval_exactly_one_entry_exit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:192)<br>[TurmiteLean.Phase2.interval_endpoints_distinct](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:173) | Normalise along S before quotient lifting; no arbitrary component or segment orientation is chosen. |
| C05 | MECHANISM §12gl/P1, 17815–17825,17851–17864 — Each full Q component has two orbits, while a native interval orbit gives one reconstructed curve | **verified under explicit conditions**; abstract finite combinatorics / general Truchet geometry | [TurmiteLean.AlternatingGraph.componentOrbitPairBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/OrbitCorrespondence.lean:306)<br>[TurmiteLean.Phase2.intervalOrbitComponentBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/OrbitReconstruction.lean:138)<br>[TurmiteLean.Phase2.intervalOrbitReconstructionBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/OrbitReconstruction.lean:146)<br>[TurmiteLean.Phase2.interval_orbit_fiber_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/OrbitReconstruction.lean:211)<br>[TurmiteLean.Phase2.interval_orbit_full_orbits_distinct](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/OrbitReconstruction.lean:205) | The general matching theorem uses orbit pairs; the geometric interval theorem uses h. Parallel S/R edges give two full-Q fixed points and one native interval fixed point. |
| C06 | MECHANISM §12gm P4, 17900–17911, versus P1 17851–17864 — Calling full-Q orbits companions/pieces/curves without grouping pairs | **ambiguous/misworded**; manuscript notation | [TurmiteLean.Phase2.interval_orbit_two_full_orbit_fiber](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/OrbitReconstruction.lean:199)<br>[TurmiteLean.Phase2.OrbitExamples.shared_two_distinct_singleton_full_orbits](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/OrbitReconstructionExamples.lean:74) | P4 still needs orbit pairs on full ports, an explicit entry restriction, or Qhat on intervals. D1/D2 resolve the representation; no hypergraph theorem is thereby proved. |
| C07 | D0/D4a quotient discussion; MECHANISM §12gm entry-end answer — Naively descending kappa through arbitrary S-edge representatives | **disproved by verified counterexample**; abstract finite combinatorics / actual geometry | [TurmiteLean.Phase2.SwitchExamples.adjacent_naive_descent_failure](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:249) | Use e or s. Two endpoints of A have equal S-edge labels but kappa_x yields B versus A. |
| C08 | D0 central obstruction; MECHANISM §12gm §0/answer — Obstruction to naive [p] -> [Q(p)] quotient descent | **paper-derived only**; abstract finite combinatorics | No corresponding named formal result | It is not generally well-defined: descent would require Q S=S Q, hence R=S R S. In the actual adjacent x-only state U=toggle(blank,x), Q_U(xN) labels B while Q_U(yN) labels D, although xN,yN label A. This follows from the proved entry-successor and exit-reverse tables; the old-state two-cycle alone would not witness failure. This Q-specific calculation is a paper consequence of the physical tables, not a separately named Lean counterexample. The kappa-specific failure is kernel proved in C07. |
| C09 | MECHANISM §12gm P3 and answer, 17882–17898,17945–17949 — Qhat = e inverse (S R restricted to entries) e; physical successor formula | **fully kernel verified**; general Truchet geometry | [TurmiteLean.Phase2.segmentPermutation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:57)<br>[TurmiteLean.Phase2.segment_successor_formula](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:84)<br>[TurmiteLean.Phase2.segment_left_inv](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:75)<br>[TurmiteLean.Phase2.segment_right_inv](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:79) | The permutation is defined without orbits/components. Its end is an entry; successor uses the actual final repairing matching. |
| C10 | MECHANISM §12gm §0/P3; referee4 §3.2, 219–232 — Entry ends use Q forward; exit starts use Q inverse forward | **fully kernel verified**; general Truchet geometry | [TurmiteLean.Phase2.segment_successor_end](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:90)<br>[TurmiteLean.Phase2.segment_successor_start](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:107)<br>[TurmiteLean.Phase2.current_successor_end](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:91)<br>[TurmiteLean.Phase2.current_successor_start](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:109)<br>[TurmiteLean.Phase2.SwitchExamples.adjacent_exit_directions_differ](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:239) | Using Q on exit starts reverses the physical traversal. The actual three-cycle test detects the error, unlike singleton examples. |
| C11 | MECHANISM §12gm P2,17866–17880; §12gn,17953–17975; referee4 §2.2,82–114 — Intermediate permutations retain the full-F S and 2M carrier | **verified under explicit conditions**; general Truchet geometry | [TurmiteLean.SequentialRepairing.termination_transport](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/SequentialRepairing.lean:26)<br>[TurmiteLean.SequentialRepairing.segment_matching_transport](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/SequentialRepairing.lean:33)<br>[TurmiteLean.Phase2.currentSegmentPermutation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:63)<br>[TurmiteLean.Phase2.current_permutation_final](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:132)<br>[TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:216) | Algebra allows arbitrary U; actual U-curve interpretation requires AgreeOutside T U F. The represented curves meet F, including those not touching the switched subset. Partial-F contraction is not formalised. |
| C12 | MECHANISM §12gj S1/S2 origin-subtraction branches; D0–D4b edge cases — Empty F has zero interval/native classes and no skeleton origin label | **fully kernel verified**; general Truchet geometry | [TurmiteLean.Phase2.no_interval_of_empty](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:221)<br>[TurmiteLean.Phase2.current_empty_orbit_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:375)<br>[TurmiteLean.Phase2.current_empty_orbit_count](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:379)<br>[TurmiteLean.JoinSplitIdentity.empty_affected_count](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/JoinSplitIdentity.lean:134) | Do not subtract an origin class from the empty carrier. Born-minus-one formulas require a separately justified nonempty lap branch. |
| C13 | MECHANISM §12gm P2,17866–17872; referee4 blind P2(a),124–139 — Physical four-port opposite-side kappa and current matching toggle | **fully kernel verified**; general Truchet geometry | [TurmiteLean.Phase2.cellOppositePermutation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitch.lean:71)<br>[TurmiteLean.Phase2.cell_switch_involutive](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitch.lean:64)<br>[TurmiteLean.Phase2.current_pairing_toggle_right](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitch.lean:179)<br>[TurmiteLean.Phase2.current_pairing_toggle_left](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitch.lean:196)<br>[TurmiteLean.Phase2.current_pairing_commutes_cell_switch](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitch.lean:211) | Define kappa directly; it is identity outside x and is not a global perfect matching. The complementary physical tile table proves locality. |
| C14 | MECHANISM §12gm P2 and interval answer; D4a §§5–6 — Independent end and start factors have exactly two interval labels each | **fully kernel verified**; general Truchet geometry | [TurmiteLean.Phase2.intervalEndSwitchBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:145)<br>[TurmiteLean.Phase2.intervalStartSwitchBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:149)<br>[TurmiteLean.Phase2.interval_end_switch_two_labels](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:193)<br>[TurmiteLean.Phase2.interval_start_switch_two_labels](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:217) | End/right support and start/left support differ. No relative-product definition encodes desired locality; empty intervals are included. |
| C15 | MECHANISM §12gm P2; D4a §6 — Right/end and left/start updates, relative products and factor conjugacy | **fully kernel verified**; abstract finite combinatorics / physical geometry | [TurmiteLean.Phase2.current_switch_right](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:242)<br>[TurmiteLean.Phase2.current_switch_left](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:251)<br>[TurmiteLean.Phase2.current_switch_right_relative](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:263)<br>[TurmiteLean.Phase2.current_switch_left_relative](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:268)<br>[TurmiteLean.Phase2.current_switch_left_factor_static](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:288)<br>[TurmiteLean.Phase2.current_switch_inverse_right](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:273)<br>[TurmiteLean.Phase2.current_switch_inverse_left](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:280) | Keep the two composition sides and the factor conjugacy distinct; all hold for arbitrary U without outside agreement. |
| C16 | D4a §§6,8; manuscript P2 read without typed factors — Always equal relatives, end factor on the left, or successor update by end conjugation | **disproved by verified counterexample**; actual general Truchet geometry | [TurmiteLean.Phase2.SwitchExamples.adjacent_relative_products_differ](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:151)<br>[TurmiteLean.Phase2.SwitchExamples.adjacent_wrong_left_update](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:388)<br>[TurmiteLean.Phase2.SwitchExamples.adjacent_update_not_end_conjugation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:397) | The adjacent right factor is (AB), left is (BD). These are specific verified negative identities; a generic arbitrary-conjugacy theorem is not claimed. |
| C17 | MECHANISM §12gm P2,17866–17872; D4a §7 — Same-family commutation and ordered interval products are order independent | **fully kernel verified**; abstract finite combinatorics / physical geometry | [TurmiteLean.Phase2.cell_opposite_commute](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:7)<br>[TurmiteLean.Phase2.interval_end_switch_commute](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:25)<br>[TurmiteLean.Phase2.interval_start_switch_commute](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:35)<br>[TurmiteLean.Phase2.end_product_perm](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:112)<br>[TurmiteLean.Phase2.start_product_perm](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:121)<br>[TurmiteLean.Phase2.order_products_independent](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:133)<br>[TurmiteLean.Phase2.current_permutation_prefix_factorisation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:141)<br>[TurmiteLean.Phase2.final_permutation_factorisation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:189) | Chronological end product is on the right; reverse chronological start product on the left. Duplicate-free Order scope is explicit. Full-port global product notation has no dedicated named product package; its algebra is a paper consequence of the local identities and commutation. |
| C18 | D4a §7 / P2 commutation read across different label carriers — Mixed end/start factors always commute or curve-class carriers stay fixed | **disproved by verified counterexample**; actual general Truchet geometry | [TurmiteLean.Phase2.SwitchExamples.adjacent_mixed_noncommutation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:173)<br>[TurmiteLean.Phase2.SwitchExamples.shared_adjacent_native_two_orders](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:364) | Both fixed endpoint families commute separately. End-x/start-y do not. Current quotient counts differ across joins/splits, so current curve classes are not a fixed permutation-label carrier. |
| C19 | MECHANISM §12gm P3/P1(e); D1/D2/D4a §9 — Native relations arise from successor powers, independently of geometry | **fully kernel verified**; abstract finite combinatorics | [TurmiteLean.Phase2.IntervalOrbit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:150)<br>[TurmiteLean.Phase2.intervalOrbitSetoid](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:173)<br>[TurmiteLean.Phase2.CurrentIntervalOrbit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:43)<br>[TurmiteLean.Phase2.currentIntervalOrbitSetoid](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:66)<br>[TurmiteLean.Phase2.current_interval_orbit_iff_port_orbit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:117)<br>[TurmiteLean.Phase2.current_interval_orbit_iff_connected](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:138) | D4b current quotient varies with U. D2 final quotient is not silently reused as a current-U quotient. |
| C20 | MECHANISM §12gm P2 full-F reading; referee4 §2.2 — Current native classes reconstruct actual intermediate affected U-curves | **verified under explicit conditions**; general Truchet geometry | [TurmiteLean.Phase2.currentIntervalOrbitComponentBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:207)<br>[TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:216)<br>[TurmiteLean.Phase2.current_reconstruction_at](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:244)<br>[TurmiteLean.Phase2.current_interval_orbit_iff_curve](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:249) | h and AgreeOutside are indispensable for actual curve reconstruction. The component quotient comparison itself needs no outside agreement. |
| C21 | MECHANISM §12gm P2prime,17873–17880; referee4 §2.3,115–153 — Same-current-orbit end labels characterize a physical split, with native ±1 counts | **verified under explicit conditions**; general Truchet geometry | [TurmiteLean.Phase2.current_split_iff_interval_orbit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:255)<br>[TurmiteLean.Phase2.current_join_iff_not_interval_orbit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:273)<br>[TurmiteLean.Phase2.currentNativeOrbitCount](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:284)<br>[TurmiteLean.Phase2.current_switch_cycle_count](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:308)<br>[TurmiteLean.Phase2.current_split_iff_count_increases](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:321)<br>[TurmiteLean.Phase2.current_join_iff_count_decreases](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:330) | The native count is defined by its own finite quotient before transfer. Singleton termination is derived. A generic arbitrary-permutation cycle-cut theorem is optional and remains unimplemented. |
| C22 | MECHANISM §12gj S2(iii),17649–17659; §12gl,17777–17796; §12gm P2prime — Native stage/endpoint ledgers and order-independent totals | **verified under explicit conditions**; general Truchet geometry | [TurmiteLean.Phase2.current_stage_cycle_surgery](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:352)<br>[TurmiteLean.Phase2.current_stage_cycle_ledger](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:339)<br>[TurmiteLean.Phase2.current_endpoint_cycle_ledger](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:346)<br>[TurmiteLean.Phase2.current_event_total](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:361)<br>[TurmiteLean.Phase2.current_event_counts_order_independent](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:366) | Counts include all curves meeting F. Join decreases, split increases; c_final+J=c_initial+S, J+S=M. Attached/Born substitutions remain external. |
| C23 | MECHANISM §12gl,17777–17796; §12gm P2prime — Generic half-sum, parity and absolute-bound consequences of the ledger | **paper-derived only**; abstract finite combinatorics | [TurmiteLean.JoinSplitIdentity.endpoint_identity_nat](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/JoinSplitIdentity.lean:93)<br>[TurmiteLean.JoinSplitIdentity.endpoint_identity_int](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/JoinSplitIdentity.lean:98)<br>[TurmiteLean.JoinSplitIdentity.event_total](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/JoinSplitIdentity.lean:107) | Integer algebra yields 2J=M+c_initial-c_final and 2S=M-c_initial+c_final, parity and the absolute bound. No named generic half-sum/parity/bound theorem is present; lap-variable identification is not supplied. |
| C24 | MECHANISM §12gj S1prime,17645–17647; §12gm answer,17945–17949 — Canonical raw interval support and optional integer box, including empty raw support | **verified under explicit conditions**; general Truchet geometry | [TurmiteLean.Phase2.intervalGeometricSegmentBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalGeometry.lean:10)<br>[TurmiteLean.Phase2.interval_box_exact](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalGeometry.lean:40)<br>[TurmiteLean.Phase2.interval_empty_support](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalGeometry.lean:87)<br>[TurmiteLean.Phase2.interval_empty_box](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalGeometry.lean:93)<br>[TurmiteLean.Phase2.interval_box_orientation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalGeometry.lean:71) | Boxes are extrema of arc-supporting cell coordinates; empty raw supports give the empty optional box, not an origin point. No continuous quarter-arc or tile-square box equality is asserted. |
| C25 | MECHANISM §12gj S1prime; §12gm P1 decoration and Qhat answer — Final native orbit support and exact physical/skeleton box | **verified under explicit conditions**; general Truchet geometry | [TurmiteLean.Phase2.orbit_support_reconstruction](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalSupportReconstruction.lean:113)<br>[TurmiteLean.Phase2.orbit_exchanged_support_entry](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalSupportReconstruction.lean:92)<br>[TurmiteLean.Phase2.component_entry_at_same_cell](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalSupportReconstruction.lean:78)<br>[TurmiteLean.Phase2.orbit_box_exact](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalBoundingBox.lean:70)<br>[TurmiteLean.Phase2.orbit_box_curveBox](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalBoundingBox.lean:79)<br>[TurmiteLean.Phase2.orbit_box_skeletonBox](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalBoundingBox.lean:89)<br>[TurmiteLean.Phase2.orbit_box_on_enumeration](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalBoundingBox.lean:100) | Use raw interval boxes plus associated exchanged-cell contributions. Same-cell entry witnesses come from physical R, not S-normalization, which can change cells across an empty interval. D3 is final-state-specific. |
| C26 | MECHANISM §12gm answer,17945–17949; referee4 blind P1(d/e),73–103 — Literal beta-hat decoration at both endpoints, and a box over either full-Q orbit | **paper-derived only**; general Truchet geometry | [TurmiteLean.Phase2.orbit_exchanged_support_entry](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalSupportReconstruction.lean:92)<br>[TurmiteLean.Phase2.orbit_box_curveBox](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalBoundingBox.lean:79)<br>[TurmiteLean.Phase2.segment_successor_start](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:107)<br>[TurmiteLean.Phase2.interval_orbit_fiber_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/OrbitReconstruction.lean:211) | The proved D3 formula is equivalent at component level; rebundling both endpoint points into one beta-hat per interval is paper-derived, not a separately defined/proved decoration API. The exact full-Q delta-per-orbit presentation is not a named formal theorem; its population-bin reading is unformalised. |
| C27 | MECHANISM §12gj S5prime,17689–17702; §12gm P5,17923–17937; referee4 §2.5 — Strict box enlargement implies diameter or bin growth | **ambiguous/misworded**; integer geometry / manuscript wording | [TurmiteLean.Phase2.orbit_box_extrema](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalBoundingBox.lean:95) | Strict hull enlargement can leave inclusive diameter unchanged; an increase in diameter can leave its power-of-two bin unchanged. For cells (0,0),(4,0), adding (2,1) enlarges the box with D=5 unchanged; adding (5,0) gives D=6, still bin 2. These are paper arithmetic examples, not new legal-companion Lean counterexamples. There is no diameter/bin API in the library. |
| C28 | MECHANISM §12gm P3,17882–17898; referee4 §3.1,209–217 — Unified actual local linking rule | **fully kernel verified**; general Truchet geometry | [TurmiteLean.Phase2.physical_local_routing](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:185)<br>[TurmiteLean.Phase2.current_successor_formula](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:85)<br>[TurmiteLean.Phase2.current_pairing_toggle_right](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitch.lean:179) | The general local two-old-arc routing is proved. Calling its arcs Gamma or companion/site labels is a further participant/visit bridge, not contained in termination. |
| C29 | MECHANISM §12gm P3/P4/P5,17882–17937 — Gamma/companion indexed cyclic words, attachments, hypergraph locality and flanking bins | **unformalised**; LLRR-specific participants / new combinatorics | No corresponding named formal result | No Gamma/companion/site-index model, attachment hypergraph, invariant hypergraph restriction, E_k additivity or flanking criterion is implemented. General permutation partition/local routing supplies premises only; D5 is not started. |
| C30 | MECHANISM §12gm P4 remarks,17912–17921; referee4 §§4,271–340 — Jordan/Omega same-side chord noncrossing and q=1+s2-2j_D participant formula | **unformalised**; planar topology / LLRR participants | No corresponding named formal result | The reference gives paper proofs and empirical counterexamples to all-D-splits. Lean has no Jordan curve/chord/side model. The generic affected ledger does not identify a Gamma self-surgery piece count. |
| C31 | MECHANISM §12gj S1/S2/S5prime/S3; §12gm P1(ii),P5; corrected §12gn — Lost/Born/origin, retained companions, skeleton deletion-test minimality and bin populations | **unformalised**; LLRR-specific dynamics / additional geometry | No corresponding named formal result | Affected classes are not identified with Lost=Gamma+attached or Born+origin. No distinguished m0 API, whole-companion retention, legal-realization minimality examples or E_k/A_k bin eligibility is formalised. Handle M=0 separately before minus-one formulas. |
| C32 | referee4 blind P2(a),124–139; corrected MECHANISM P2,17866–17872 — The blind derivation local-arrow computation | **ambiguous/misworded**; editorial discrepancy | [TurmiteLean.Phase2.tile_toggle_right](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitch.lean:38)<br>[TurmiteLean.Phase2.tile_toggle_left](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitch.lean:41)<br>[TurmiteLean.Phase2.physical_pairing_table](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitch.lean:27) | Given R_old={ab,cd}, R={ad,bc}, replace a ->R b ->R_old c with a ->R d ->R_old c, and b ->R a ->R_old d with b ->R c ->R_old d. The double-transposition result is correct; no reference is edited. |
| C33 | MECHANISM §12gj/§12gl/§12gm closing paragraphs; §12gn standing — LLRR closure, contact/hypergraph laws, octave statistics and scaling exponents | **unformalised**; LLRR-specific dynamics / probability | No corresponding named formal result | No statistical law, finite-support closure, Born/origin population identification or exponent follows from the finite kernel programme. The references also explicitly decline a scaling closure. |

## Exact formal types and logical dependencies

All types below are copied from the accepted kernel inventory; implicit parameters are exposed. Definitions are distinguished from theorems in the recorded declaration index. The abstract matching/finite-cardinality library feeds extraction and canonical endpoints; these feed D2 quotient reconstruction, D3 support/hulls, and D4b switch/current-orbit algebra. Actual geometry is reached through B2/C2, never by defining the desired orbit relation through connectivity. LLRR participants and bins are separate unproved interfaces.

### TurmiteLean.ExchangedCells.port_cardinality

Claim anchors: C01. Kind: theorem.

```lean
TurmiteLean.ExchangedCells.port_cardinality : ∀ (F : TurmiteLean.ExchangedCells),
  TurmiteLean.HasCardinality F.Port (4 * F.size)
```

### TurmiteLean.Phase2.intervalEntryBijection

Claim anchors: C01, C04. Kind: def.

```lean
TurmiteLean.Phase2.intervalEntryBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Bijection (TurmiteLean.Phase2.Interval T F h) (TurmiteLean.Phase2.EntryPort F)
```

### TurmiteLean.Phase2.entry_port_cardinality

Claim anchors: C01. Kind: theorem.

```lean
TurmiteLean.Phase2.entry_port_cardinality : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SegmentExtraction.Terminates T F →
    TurmiteLean.HasCardinality (TurmiteLean.Phase2.EntryPort F) (2 * F.size)
```

### TurmiteLean.Phase2.exit_port_cardinality

Claim anchors: C01. Kind: theorem.

```lean
TurmiteLean.Phase2.exit_port_cardinality : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SegmentExtraction.Terminates T F → TurmiteLean.HasCardinality (TurmiteLean.Phase2.ExitPort F) (2 * F.size)
```

### TurmiteLean.SegmentExtraction.segment_edge_cardinality

Claim anchors: C01. Kind: theorem.

```lean
TurmiteLean.SegmentExtraction.segment_edge_cardinality : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (termination : TurmiteLean.SegmentExtraction.Terminates T F),
  TurmiteLean.HasCardinality (TurmiteLean.SegmentExtraction.matching T F termination).Edge (2 * F.size)
```

### TurmiteLean.SegmentExtraction.finite_affected_implies_termination

Claim anchors: C02. Kind: theorem.

```lean
TurmiteLean.SegmentExtraction.finite_affected_implies_termination : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SegmentExtraction.AffectedOldFinite T F → TurmiteLean.SegmentExtraction.Terminates T F
```

### TurmiteLean.GeometricExamples.uniform_not_terminates

Claim anchors: C02. Kind: theorem.

```lean
TurmiteLean.GeometricExamples.uniform_not_terminates : ¬TurmiteLean.SegmentExtraction.Terminates
    TurmiteLean.GeometricExamples.uniform TurmiteLean.GeometricExamples.single
```

### TurmiteLean.TruchetOrientation.cross_entry

Claim anchors: C03. Kind: theorem.

```lean
TurmiteLean.TruchetOrientation.cross_entry : ∀ (r : TurmiteLean.LatticeHalfEdge),
  TurmiteLean.TruchetOrientation.isEntry (TurmiteLean.cross r) = !TurmiteLean.TruchetOrientation.isEntry r
```

### TurmiteLean.TruchetOrientation.internal_entry

Claim anchors: C03. Kind: theorem.

```lean
TurmiteLean.TruchetOrientation.internal_entry : ∀ (T : TurmiteLean.Configuration) (r : TurmiteLean.LatticeHalfEdge),
  TurmiteLean.TruchetOrientation.isEntry (T.internal r) = !TurmiteLean.TruchetOrientation.isEntry r
```

### TurmiteLean.TruchetOrientation.segment_entry

Claim anchors: C03. Kind: theorem.

```lean
TurmiteLean.TruchetOrientation.segment_entry : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : F.Port),
  TurmiteLean.TruchetOrientation.isEntry (F.global ((TurmiteLean.SegmentExtraction.matching T F h).mate p)) =
    !TurmiteLean.TruchetOrientation.isEntry (F.global p)
```

### TurmiteLean.Phase2.old_pairing_flip

Claim anchors: C03. Kind: theorem.

```lean
TurmiteLean.Phase2.old_pairing_flip : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells) (p : F.Port),
  TurmiteLean.Phase2.entryFlag F ((TurmiteLean.SequentialRepairing.localMatching T F).mate p) =
    !TurmiteLean.Phase2.entryFlag F p
```

### TurmiteLean.Phase2.physical_pairing_table

Claim anchors: C03, C32. Kind: theorem.

```lean
TurmiteLean.Phase2.physical_pairing_table : ∀ (c : TurmiteLean.Cell) (t : TurmiteLean.Tile),
  have a := if TurmiteLean.oddColour c = true then TurmiteLean.Side.east else TurmiteLean.Side.north;
  have z := a.opposite;
  TurmiteLean.TruchetOrientation.isEntry { cell := c, side := a } = true ∧
    TurmiteLean.TruchetOrientation.isEntry { cell := c, side := z } = true ∧
      TurmiteLean.TruchetOrientation.isEntry { cell := c, side := t.mate a } = false ∧
        TurmiteLean.TruchetOrientation.isEntry { cell := c, side := t.mate z } = false ∧
          t.switch.mate a = t.mate z ∧ t.switch.mate z = t.mate a
```

### TurmiteLean.Phase2.normalize_segment

Claim anchors: C04. Kind: theorem.

```lean
TurmiteLean.Phase2.normalize_segment : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : F.Port),
  TurmiteLean.Phase2.normalize T F h ((TurmiteLean.SegmentExtraction.matching T F h).mate p) =
    TurmiteLean.Phase2.normalize T F h p
```

### TurmiteLean.Phase2.interval_exactly_one_entry_exit

Claim anchors: C04. Kind: theorem.

```lean
TurmiteLean.Phase2.interval_exactly_one_entry_exit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  (∃ p,
      (TurmiteLean.SegmentExtraction.matching T F h).edge p.val = I ∧
        ∀ (q : TurmiteLean.Phase2.EntryPort F), (TurmiteLean.SegmentExtraction.matching T F h).edge q.val = I → q = p) ∧
    ∃ p,
      (TurmiteLean.SegmentExtraction.matching T F h).edge p.val = I ∧
        ∀ (q : TurmiteLean.Phase2.ExitPort F), (TurmiteLean.SegmentExtraction.matching T F h).edge q.val = I → q = p
```

### TurmiteLean.Phase2.interval_endpoints_distinct

Claim anchors: C04. Kind: theorem.

```lean
TurmiteLean.Phase2.interval_endpoints_distinct : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  (TurmiteLean.Phase2.intervalStart T F h I).val ≠ (TurmiteLean.Phase2.intervalEnd T F h I).val
```

### TurmiteLean.AlternatingGraph.componentOrbitPairBijection

Claim anchors: C05. Kind: def.

```lean
@TurmiteLean.AlternatingGraph.componentOrbitPairBijection : {P : Type u_1} →
  (G : TurmiteLean.AlternatingGraph P) → TurmiteLean.Bijection G.Component G.OrbitPair
```

### TurmiteLean.Phase2.intervalOrbitComponentBijection

Claim anchors: C05. Kind: def.

```lean
TurmiteLean.Phase2.intervalOrbitComponentBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Bijection (TurmiteLean.Phase2.IntervalOrbitClass T F h)
        (TurmiteLean.GeometricSkeleton.graph T F h).Component
```

### TurmiteLean.Phase2.intervalOrbitReconstructionBijection

Claim anchors: C05. Kind: def.

```lean
TurmiteLean.Phase2.intervalOrbitReconstructionBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Bijection (TurmiteLean.Phase2.IntervalOrbitClass T F h)
        (F.AffectedComponents (F.switchConfiguration T))
```

### TurmiteLean.Phase2.interval_orbit_fiber_cardinality

Claim anchors: C05, C26. Kind: theorem.

```lean
TurmiteLean.Phase2.interval_orbit_fiber_cardinality : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h),
  TurmiteLean.HasCardinality
    { o //
      (TurmiteLean.GeometricSkeleton.graph T F h).orbitComponent o = TurmiteLean.Phase2.intervalOrbitComponent T F h O }
    2
```

### TurmiteLean.Phase2.interval_orbit_full_orbits_distinct

Claim anchors: C05. Kind: theorem.

```lean
TurmiteLean.Phase2.interval_orbit_full_orbits_distinct : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (I : TurmiteLean.Phase2.Interval T F h),
  (TurmiteLean.GeometricSkeleton.graph T F h).orbitClass (TurmiteLean.Phase2.intervalEnd T F h I).val ≠
    (TurmiteLean.GeometricSkeleton.graph T F h).orbitClass
      ((TurmiteLean.SegmentExtraction.matching T F h).mate (TurmiteLean.Phase2.intervalEnd T F h I).val)
```

### TurmiteLean.Phase2.interval_orbit_two_full_orbit_fiber

Claim anchors: C06. Kind: theorem.

```lean
TurmiteLean.Phase2.interval_orbit_two_full_orbit_fiber : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (O : TurmiteLean.Phase2.IntervalOrbitClass T F h),
  Nonempty
    (TurmiteLean.Bijection Bool
      { o //
        (TurmiteLean.GeometricSkeleton.graph T F h).orbitComponent o =
          TurmiteLean.Phase2.intervalOrbitComponent T F h O })
```

### TurmiteLean.Phase2.OrbitExamples.shared_two_distinct_singleton_full_orbits

Claim anchors: C06. Kind: theorem.

```lean
TurmiteLean.Phase2.OrbitExamples.shared_two_distinct_singleton_full_orbits : ∀
  (p : TurmiteLean.GeometricExamples.single.Port),
  (TurmiteLean.GeometricSkeleton.graph TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
            TurmiteLean.GeometricExamples.shared_terminates).orbitClass
        p ≠
      (TurmiteLean.GeometricSkeleton.graph TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
            TurmiteLean.GeometricExamples.shared_terminates).orbitClass
        ((TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.sharedOld
              TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates).mate
          p) ∧
    (∀ (q : TurmiteLean.GeometricExamples.single.Port),
        (TurmiteLean.GeometricSkeleton.graph TurmiteLean.GeometricExamples.sharedOld
                TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates).Orbit
            p q ↔
          q = p) ∧
      ∀ (q : TurmiteLean.GeometricExamples.single.Port),
        (TurmiteLean.GeometricSkeleton.graph TurmiteLean.GeometricExamples.sharedOld
                TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates).Orbit
            ((TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.sharedOld
                  TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates).mate
              p)
            q ↔
          q =
            (TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.sharedOld
                  TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates).mate
              p
```

### TurmiteLean.Phase2.SwitchExamples.adjacent_naive_descent_failure

Claim anchors: C07. Kind: theorem.

```lean
TurmiteLean.Phase2.SwitchExamples.adjacent_naive_descent_failure : (TurmiteLean.SegmentExtraction.matching
          TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯).edge
      (TurmiteLean.Phase2.SwitchExamples.adjEntry 0).val =
    (TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
          ⋯).edge
      (TurmiteLean.ReconstructionExamples.computedEndpoint TurmiteLean.GeometricExamples.adjacent
        (TurmiteLean.Phase2.SwitchExamples.adjEntry 0).val) ∧
  (TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
          ⋯).edge
      (TurmiteLean.Phase2.cellOpposite TurmiteLean.GeometricExamples.adjacent TurmiteLean.Phase2.SwitchExamples.adjX
        (TurmiteLean.Phase2.SwitchExamples.adjEntry 0).val) ≠
    (TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
          ⋯).edge
      (TurmiteLean.Phase2.cellOpposite TurmiteLean.GeometricExamples.adjacent TurmiteLean.Phase2.SwitchExamples.adjX
        (TurmiteLean.ReconstructionExamples.computedEndpoint TurmiteLean.GeometricExamples.adjacent
          (TurmiteLean.Phase2.SwitchExamples.adjEntry 0).val))
```

### TurmiteLean.Phase2.segmentPermutation

Claim anchors: C09. Kind: def.

```lean
TurmiteLean.Phase2.segmentPermutation : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Bijection (TurmiteLean.Phase2.Interval T F h) (TurmiteLean.Phase2.Interval T F h)
```

### TurmiteLean.Phase2.segment_successor_formula

Claim anchors: C09. Kind: theorem.

```lean
TurmiteLean.Phase2.segment_successor_formula : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalSuccessor T F h I =
    (TurmiteLean.SegmentExtraction.matching T F h).edge
      ((TurmiteLean.GeometricSkeleton.repairingMatching T F).mate (TurmiteLean.Phase2.intervalEnd T F h I).val)
```

### TurmiteLean.Phase2.segment_left_inv

Claim anchors: C09. Kind: theorem.

```lean
TurmiteLean.Phase2.segment_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalPredecessor T F h (TurmiteLean.Phase2.intervalSuccessor T F h I) = I
```

### TurmiteLean.Phase2.segment_right_inv

Claim anchors: C09. Kind: theorem.

```lean
TurmiteLean.Phase2.segment_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalPredecessor T F h I) = I
```

### TurmiteLean.Phase2.segment_successor_end

Claim anchors: C10. Kind: theorem.

```lean
TurmiteLean.Phase2.segment_successor_end : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalEnd T F h (TurmiteLean.Phase2.intervalSuccessor T F h I) =
    TurmiteLean.Phase2.entryProduct T F h (TurmiteLean.Phase2.intervalEnd T F h I)
```

### TurmiteLean.Phase2.segment_successor_start

Claim anchors: C10, C26. Kind: theorem.

```lean
TurmiteLean.Phase2.segment_successor_start : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalStart T F h (TurmiteLean.Phase2.intervalSuccessor T F h I) =
    TurmiteLean.Phase2.exitProductInverse T F h (TurmiteLean.Phase2.intervalStart T F h I)
```

### TurmiteLean.Phase2.current_successor_end

Claim anchors: C10. Kind: theorem.

```lean
TurmiteLean.Phase2.current_successor_end : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalEnd T F h (TurmiteLean.Phase2.currentSuccessor T F h U I) =
    TurmiteLean.Phase2.currentEntryProduct T F h U (TurmiteLean.Phase2.intervalEnd T F h I)
```

### TurmiteLean.Phase2.current_successor_start

Claim anchors: C10. Kind: theorem.

```lean
TurmiteLean.Phase2.current_successor_start : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalStart T F h (TurmiteLean.Phase2.currentSuccessor T F h U I) =
    TurmiteLean.Phase2.currentExitForward T F h U (TurmiteLean.Phase2.intervalStart T F h I)
```

### TurmiteLean.Phase2.SwitchExamples.adjacent_exit_directions_differ

Claim anchors: C10. Kind: theorem.

```lean
TurmiteLean.Phase2.SwitchExamples.adjacent_exit_directions_differ : TurmiteLean.Phase2.currentExitForward
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.SequentialRepairing.toggle TurmiteLean.GeometricExamples.blank
      TurmiteLean.Phase2.SwitchExamples.adjX.val) ≠
  TurmiteLean.Phase2.currentExitReverse TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.SequentialRepairing.toggle TurmiteLean.GeometricExamples.blank
      TurmiteLean.Phase2.SwitchExamples.adjX.val)
```

### TurmiteLean.SequentialRepairing.termination_transport

Claim anchors: C11. Kind: theorem.

```lean
TurmiteLean.SequentialRepairing.termination_transport : ∀ (T U : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SequentialRepairing.AgreeOutside T U F →
    TurmiteLean.SegmentExtraction.Terminates T F → TurmiteLean.SegmentExtraction.Terminates U F
```

### TurmiteLean.SequentialRepairing.segment_matching_transport

Claim anchors: C11. Kind: theorem.

```lean
TurmiteLean.SequentialRepairing.segment_matching_transport : ∀ (T U : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SequentialRepairing.AgreeOutside T U F →
    ∀ (hT : TurmiteLean.SegmentExtraction.Terminates T F) (hU : TurmiteLean.SegmentExtraction.Terminates U F),
      TurmiteLean.SegmentExtraction.matching U F hU = TurmiteLean.SegmentExtraction.matching T F hT
```

### TurmiteLean.Phase2.currentSegmentPermutation

Claim anchors: C11. Kind: def.

```lean
TurmiteLean.Phase2.currentSegmentPermutation : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Configuration →
        TurmiteLean.Bijection (TurmiteLean.Phase2.Interval T F h) (TurmiteLean.Phase2.Interval T F h)
```

### TurmiteLean.Phase2.current_permutation_final

Claim anchors: C11. Kind: theorem.

```lean
TurmiteLean.Phase2.current_permutation_final : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F),
  TurmiteLean.Phase2.currentSegmentPermutation T F h (F.switchConfiguration T) =
    TurmiteLean.Phase2.segmentPermutation T F h
```

### TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection

Claim anchors: C11, C20. Kind: def.

```lean
TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (U : TurmiteLean.Configuration) →
        TurmiteLean.SequentialRepairing.AgreeOutside T U F →
          TurmiteLean.Bijection (TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U) (F.AffectedComponents U)
```

### TurmiteLean.Phase2.no_interval_of_empty

Claim anchors: C12. Kind: theorem.

```lean
TurmiteLean.Phase2.no_interval_of_empty : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F), F.cells = [] → ∀ (I : TurmiteLean.Phase2.Interval T F h), False
```

### TurmiteLean.Phase2.current_empty_orbit_cardinality

Claim anchors: C12. Kind: theorem.

```lean
TurmiteLean.Phase2.current_empty_orbit_cardinality : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration),
  F.cells = [] → TurmiteLean.HasCardinality (TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U) 0
```

### TurmiteLean.Phase2.current_empty_orbit_count

Claim anchors: C12. Kind: theorem.

```lean
TurmiteLean.Phase2.current_empty_orbit_count : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration),
  F.cells = [] → TurmiteLean.Phase2.currentNativeOrbitCount T F h U = 0
```

### TurmiteLean.JoinSplitIdentity.empty_affected_count

Claim anchors: C12. Kind: theorem.

```lean
TurmiteLean.JoinSplitIdentity.empty_affected_count : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells),
  F.cells = [] → TurmiteLean.ComponentCardinality.affectedCount U F = 0
```

### TurmiteLean.Phase2.cellOppositePermutation

Claim anchors: C13. Kind: def.

```lean
TurmiteLean.Phase2.cellOppositePermutation : (F : TurmiteLean.ExchangedCells) →
  F.CellIn → TurmiteLean.Bijection F.Port F.Port
```

### TurmiteLean.Phase2.cell_switch_involutive

Claim anchors: C13. Kind: theorem.

```lean
TurmiteLean.Phase2.cell_switch_involutive : ∀ (F : TurmiteLean.ExchangedCells) (x : F.CellIn) (p : F.Port),
  TurmiteLean.Phase2.cellOpposite F x (TurmiteLean.Phase2.cellOpposite F x p) = p
```

### TurmiteLean.Phase2.current_pairing_toggle_right

Claim anchors: C13, C28. Kind: theorem.

```lean
TurmiteLean.Phase2.current_pairing_toggle_right : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (x : F.CellIn) (p : F.Port),
  (TurmiteLean.SequentialRepairing.localMatching (TurmiteLean.SequentialRepairing.toggle U x.val) F).mate p =
    (TurmiteLean.SequentialRepairing.localMatching U F).mate (TurmiteLean.Phase2.cellOpposite F x p)
```

### TurmiteLean.Phase2.current_pairing_toggle_left

Claim anchors: C13. Kind: theorem.

```lean
TurmiteLean.Phase2.current_pairing_toggle_left : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (x : F.CellIn) (p : F.Port),
  (TurmiteLean.SequentialRepairing.localMatching (TurmiteLean.SequentialRepairing.toggle U x.val) F).mate p =
    TurmiteLean.Phase2.cellOpposite F x ((TurmiteLean.SequentialRepairing.localMatching U F).mate p)
```

### TurmiteLean.Phase2.current_pairing_commutes_cell_switch

Claim anchors: C13. Kind: theorem.

```lean
TurmiteLean.Phase2.current_pairing_commutes_cell_switch : ∀ (U : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (x : F.CellIn) (p : F.Port),
  (TurmiteLean.SequentialRepairing.localMatching U F).mate (TurmiteLean.Phase2.cellOpposite F x p) =
    TurmiteLean.Phase2.cellOpposite F x ((TurmiteLean.SequentialRepairing.localMatching U F).mate p)
```

### TurmiteLean.Phase2.intervalEndSwitchBijection

Claim anchors: C14. Kind: def.

```lean
TurmiteLean.Phase2.intervalEndSwitchBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      F.CellIn → TurmiteLean.Bijection (TurmiteLean.Phase2.Interval T F h) (TurmiteLean.Phase2.Interval T F h)
```

### TurmiteLean.Phase2.intervalStartSwitchBijection

Claim anchors: C14. Kind: def.

```lean
TurmiteLean.Phase2.intervalStartSwitchBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      F.CellIn → TurmiteLean.Bijection (TurmiteLean.Phase2.Interval T F h) (TurmiteLean.Phase2.Interval T F h)
```

### TurmiteLean.Phase2.interval_end_switch_two_labels

Claim anchors: C14. Kind: theorem.

```lean
TurmiteLean.Phase2.interval_end_switch_two_labels : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn),
  ∃ A B,
    A ≠ B ∧
      TurmiteLean.Phase2.intervalEndSwitch T F h x A = B ∧
        TurmiteLean.Phase2.intervalEndSwitch T F h x B = A ∧
          ∀ (I : TurmiteLean.Phase2.Interval T F h), TurmiteLean.Phase2.intervalEndSwitch T F h x I ≠ I ↔ I = A ∨ I = B
```

### TurmiteLean.Phase2.interval_start_switch_two_labels

Claim anchors: C14. Kind: theorem.

```lean
TurmiteLean.Phase2.interval_start_switch_two_labels : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn),
  ∃ A B,
    A ≠ B ∧
      TurmiteLean.Phase2.intervalStartSwitch T F h x A = B ∧
        TurmiteLean.Phase2.intervalStartSwitch T F h x B = A ∧
          ∀ (I : TurmiteLean.Phase2.Interval T F h),
            TurmiteLean.Phase2.intervalStartSwitch T F h x I ≠ I ↔ I = A ∨ I = B
```

### TurmiteLean.Phase2.current_switch_right

Claim anchors: C15. Kind: theorem.

```lean
TurmiteLean.Phase2.current_switch_right : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (x : F.CellIn)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.SequentialRepairing.toggle U x.val) I =
    TurmiteLean.Phase2.currentSuccessor T F h U (TurmiteLean.Phase2.intervalEndSwitch T F h x I)
```

### TurmiteLean.Phase2.current_switch_left

Claim anchors: C15. Kind: theorem.

```lean
TurmiteLean.Phase2.current_switch_left : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (x : F.CellIn)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.SequentialRepairing.toggle U x.val) I =
    TurmiteLean.Phase2.intervalStartSwitch T F h x (TurmiteLean.Phase2.currentSuccessor T F h U I)
```

### TurmiteLean.Phase2.current_switch_right_relative

Claim anchors: C15. Kind: theorem.

```lean
TurmiteLean.Phase2.current_switch_right_relative : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (x : F.CellIn)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentPredecessor T F h U
      (TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.SequentialRepairing.toggle U x.val) I) =
    TurmiteLean.Phase2.intervalEndSwitch T F h x I
```

### TurmiteLean.Phase2.current_switch_left_relative

Claim anchors: C15. Kind: theorem.

```lean
TurmiteLean.Phase2.current_switch_left_relative : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (x : F.CellIn)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.SequentialRepairing.toggle U x.val)
      (TurmiteLean.Phase2.currentPredecessor T F h U I) =
    TurmiteLean.Phase2.intervalStartSwitch T F h x I
```

### TurmiteLean.Phase2.current_switch_left_factor_static

Claim anchors: C15. Kind: theorem.

```lean
TurmiteLean.Phase2.current_switch_left_factor_static : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (x : F.CellIn) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h U
      (TurmiteLean.Phase2.intervalEndSwitch T F h x (TurmiteLean.Phase2.currentPredecessor T F h U I)) =
    TurmiteLean.Phase2.intervalStartSwitch T F h x I
```

### TurmiteLean.Phase2.current_switch_inverse_right

Claim anchors: C15. Kind: theorem.

```lean
TurmiteLean.Phase2.current_switch_inverse_right : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (x : F.CellIn)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentPredecessor T F h (TurmiteLean.SequentialRepairing.toggle U x.val) I =
    TurmiteLean.Phase2.intervalEndSwitch T F h x (TurmiteLean.Phase2.currentPredecessor T F h U I)
```

### TurmiteLean.Phase2.current_switch_inverse_left

Claim anchors: C15. Kind: theorem.

```lean
TurmiteLean.Phase2.current_switch_inverse_left : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (x : F.CellIn)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentPredecessor T F h (TurmiteLean.SequentialRepairing.toggle U x.val) I =
    TurmiteLean.Phase2.currentPredecessor T F h U (TurmiteLean.Phase2.intervalStartSwitch T F h x I)
```

### TurmiteLean.Phase2.SwitchExamples.adjacent_relative_products_differ

Claim anchors: C16. Kind: theorem.

```lean
TurmiteLean.Phase2.SwitchExamples.adjacent_relative_products_differ : (fun I =>
    TurmiteLean.Phase2.currentPredecessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      TurmiteLean.GeometricExamples.blank
      (TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.SequentialRepairing.toggle TurmiteLean.GeometricExamples.blank
          TurmiteLean.Phase2.SwitchExamples.adjX.val)
        I)) ≠
  fun I =>
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.SequentialRepairing.toggle TurmiteLean.GeometricExamples.blank
      TurmiteLean.Phase2.SwitchExamples.adjX.val)
    (TurmiteLean.Phase2.currentPredecessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      TurmiteLean.GeometricExamples.blank I)
```

### TurmiteLean.Phase2.SwitchExamples.adjacent_wrong_left_update

Claim anchors: C16. Kind: theorem.

```lean
TurmiteLean.Phase2.SwitchExamples.adjacent_wrong_left_update : TurmiteLean.Phase2.currentSuccessor
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.SequentialRepairing.toggle TurmiteLean.GeometricExamples.blank
      TurmiteLean.Phase2.SwitchExamples.adjX.val) ≠
  fun I =>
  TurmiteLean.Phase2.intervalEndSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    TurmiteLean.Phase2.SwitchExamples.adjX
    (TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      TurmiteLean.GeometricExamples.blank I)
```

### TurmiteLean.Phase2.SwitchExamples.adjacent_update_not_end_conjugation

Claim anchors: C16. Kind: theorem.

```lean
TurmiteLean.Phase2.SwitchExamples.adjacent_update_not_end_conjugation : TurmiteLean.Phase2.currentSuccessor
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.SequentialRepairing.toggle TurmiteLean.GeometricExamples.blank
      TurmiteLean.Phase2.SwitchExamples.adjX.val) ≠
  fun I =>
  TurmiteLean.Phase2.intervalEndSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    TurmiteLean.Phase2.SwitchExamples.adjX
    (TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      TurmiteLean.GeometricExamples.blank
      (TurmiteLean.Phase2.intervalEndSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        TurmiteLean.Phase2.SwitchExamples.adjX I))
```

### TurmiteLean.Phase2.cell_opposite_commute

Claim anchors: C17. Kind: theorem.

```lean
TurmiteLean.Phase2.cell_opposite_commute : ∀ (F : TurmiteLean.ExchangedCells) (x y : F.CellIn) (p : F.Port),
  TurmiteLean.Phase2.cellOpposite F x (TurmiteLean.Phase2.cellOpposite F y p) =
    TurmiteLean.Phase2.cellOpposite F y (TurmiteLean.Phase2.cellOpposite F x p)
```

### TurmiteLean.Phase2.interval_end_switch_commute

Claim anchors: C17. Kind: theorem.

```lean
TurmiteLean.Phase2.interval_end_switch_commute : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x y : F.CellIn) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalEndSwitch T F h x (TurmiteLean.Phase2.intervalEndSwitch T F h y I) =
    TurmiteLean.Phase2.intervalEndSwitch T F h y (TurmiteLean.Phase2.intervalEndSwitch T F h x I)
```

### TurmiteLean.Phase2.interval_start_switch_commute

Claim anchors: C17. Kind: theorem.

```lean
TurmiteLean.Phase2.interval_start_switch_commute : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x y : F.CellIn) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalStartSwitch T F h x (TurmiteLean.Phase2.intervalStartSwitch T F h y I) =
    TurmiteLean.Phase2.intervalStartSwitch T F h y (TurmiteLean.Phase2.intervalStartSwitch T F h x I)
```

### TurmiteLean.Phase2.end_product_perm

Claim anchors: C17. Kind: theorem.

```lean
TurmiteLean.Phase2.end_product_perm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) {xs ys : List TurmiteLean.Cell},
  xs.Perm ys →
    ∀ (I : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.endSwitchProduct T F h xs I = TurmiteLean.Phase2.endSwitchProduct T F h ys I
```

### TurmiteLean.Phase2.start_product_perm

Claim anchors: C17. Kind: theorem.

```lean
TurmiteLean.Phase2.start_product_perm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) {xs ys : List TurmiteLean.Cell},
  xs.Perm ys →
    ∀ (I : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.startSwitchProduct T F h xs I = TurmiteLean.Phase2.startSwitchProduct T F h ys I
```

### TurmiteLean.Phase2.order_products_independent

Claim anchors: C17. Kind: theorem.

```lean
TurmiteLean.Phase2.order_products_independent : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (a b : TurmiteLean.SequentialRepairing.Order F)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.endSwitchProduct T F h a.cells I = TurmiteLean.Phase2.endSwitchProduct T F h b.cells I ∧
    TurmiteLean.Phase2.startSwitchProduct T F h a.cells I = TurmiteLean.Phase2.startSwitchProduct T F h b.cells I
```

### TurmiteLean.Phase2.current_permutation_prefix_factorisation

Claim anchors: C17. Kind: theorem.

```lean
TurmiteLean.Phase2.current_permutation_prefix_factorisation : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (order : TurmiteLean.SequentialRepairing.Order F) (k : Nat) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.SequentialRepairing.stage U order k) I =
      TurmiteLean.Phase2.currentSuccessor T F h U
        (TurmiteLean.Phase2.endSwitchProduct T F h (List.take k order.cells) I) ∧
    TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.SequentialRepairing.stage U order k) I =
      TurmiteLean.Phase2.startSwitchProduct T F h (List.take k order.cells)
        (TurmiteLean.Phase2.currentSuccessor T F h U I)
```

### TurmiteLean.Phase2.final_permutation_factorisation

Claim anchors: C17. Kind: theorem.

```lean
TurmiteLean.Phase2.final_permutation_factorisation : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (order : TurmiteLean.SequentialRepairing.Order F)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalSuccessor T F h I =
      TurmiteLean.Phase2.currentSuccessor T F h T (TurmiteLean.Phase2.endSwitchProduct T F h order.cells I) ∧
    TurmiteLean.Phase2.intervalSuccessor T F h I =
      TurmiteLean.Phase2.startSwitchProduct T F h order.cells (TurmiteLean.Phase2.currentSuccessor T F h T I)
```

### TurmiteLean.Phase2.SwitchExamples.adjacent_mixed_noncommutation

Claim anchors: C18. Kind: theorem.

```lean
TurmiteLean.Phase2.SwitchExamples.adjacent_mixed_noncommutation : (fun I =>
    TurmiteLean.Phase2.intervalEndSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      TurmiteLean.Phase2.SwitchExamples.adjX
      (TurmiteLean.Phase2.intervalStartSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
        ⋯ TurmiteLean.Phase2.SwitchExamples.adjY I)) ≠
  fun I =>
  TurmiteLean.Phase2.intervalStartSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    TurmiteLean.Phase2.SwitchExamples.adjY
    (TurmiteLean.Phase2.intervalEndSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      TurmiteLean.Phase2.SwitchExamples.adjX I)
```

### TurmiteLean.Phase2.SwitchExamples.shared_adjacent_native_two_orders

Claim anchors: C18. Kind: theorem.

```lean
TurmiteLean.Phase2.SwitchExamples.shared_adjacent_native_two_orders : List.map
      (fun k =>
        TurmiteLean.Phase2.currentNativeOrbitCount TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.adjacent TurmiteLean.JoinSplitExamples.shared_adjacent_terminates
          (TurmiteLean.SequentialRepairing.stage TurmiteLean.GeometricExamples.sharedOld
            (TurmiteLean.SequentialRepairing.canonicalOrder TurmiteLean.GeometricExamples.adjacent) k))
      (List.range 3) =
    [2, 3, 2] ∧
  List.map
      (fun k =>
        TurmiteLean.Phase2.currentNativeOrbitCount TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.adjacent TurmiteLean.JoinSplitExamples.shared_adjacent_terminates
          (TurmiteLean.SequentialRepairing.stage TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.JoinSplitExamples.adjacentReverse k))
      (List.range 3) =
    [2, 1, 2]
```

### TurmiteLean.Phase2.IntervalOrbit

Claim anchors: C19. Kind: def.

```lean
TurmiteLean.Phase2.IntervalOrbit : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Phase2.Interval T F h → TurmiteLean.Phase2.Interval T F h → Prop
```

### TurmiteLean.Phase2.intervalOrbitSetoid

Claim anchors: C19. Kind: def.

```lean
TurmiteLean.Phase2.intervalOrbitSetoid : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) → Setoid (TurmiteLean.Phase2.Interval T F h)
```

### TurmiteLean.Phase2.CurrentIntervalOrbit

Claim anchors: C19. Kind: def.

```lean
TurmiteLean.Phase2.CurrentIntervalOrbit : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Configuration → TurmiteLean.Phase2.Interval T F h → TurmiteLean.Phase2.Interval T F h → Prop
```

### TurmiteLean.Phase2.currentIntervalOrbitSetoid

Claim anchors: C19. Kind: def.

```lean
TurmiteLean.Phase2.currentIntervalOrbitSetoid : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Configuration → Setoid (TurmiteLean.Phase2.Interval T F h)
```

### TurmiteLean.Phase2.current_interval_orbit_iff_port_orbit

Claim anchors: C19. Kind: theorem.

```lean
TurmiteLean.Phase2.current_interval_orbit_iff_port_orbit : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (I J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h U I J ↔
    (TurmiteLean.SequentialRepairing.fixedSkeleton T F h U).Orbit (TurmiteLean.Phase2.intervalEnd T F h I).val
      (TurmiteLean.Phase2.intervalEnd T F h J).val
```

### TurmiteLean.Phase2.current_interval_orbit_iff_connected

Claim anchors: C19. Kind: theorem.

```lean
TurmiteLean.Phase2.current_interval_orbit_iff_connected : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (I J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h U I J ↔
    (TurmiteLean.SequentialRepairing.fixedSkeleton T F h U).Connected (TurmiteLean.Phase2.intervalEnd T F h I).val
      (TurmiteLean.Phase2.intervalEnd T F h J).val
```

### TurmiteLean.Phase2.currentIntervalOrbitComponentBijection

Claim anchors: C20. Kind: def.

```lean
TurmiteLean.Phase2.currentIntervalOrbitComponentBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (U : TurmiteLean.Configuration) →
        TurmiteLean.Bijection (TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U)
          (TurmiteLean.SequentialRepairing.fixedSkeleton T F h U).Component
```

### TurmiteLean.Phase2.current_reconstruction_at

Claim anchors: C20. Kind: theorem.

```lean
TurmiteLean.Phase2.current_reconstruction_at : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (agree : TurmiteLean.SequentialRepairing.AgreeOutside T U F) (I : TurmiteLean.Phase2.Interval T F h),
  (TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection T F h U agree).toFun
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h U I) =
    ⟨U.curveComponent (F.global (TurmiteLean.Phase2.intervalEnd T F h I).val), ⋯⟩
```

### TurmiteLean.Phase2.current_interval_orbit_iff_curve

Claim anchors: C20. Kind: theorem.

```lean
TurmiteLean.Phase2.current_interval_orbit_iff_curve : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration),
  TurmiteLean.SequentialRepairing.AgreeOutside T U F →
    ∀ (I J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.CurrentIntervalOrbit T F h U I J ↔
        U.CurveConnected (F.global (TurmiteLean.Phase2.intervalEnd T F h I).val)
          (F.global (TurmiteLean.Phase2.intervalEnd T F h J).val)
```

### TurmiteLean.Phase2.current_split_iff_interval_orbit

Claim anchors: C21. Kind: theorem.

```lean
TurmiteLean.Phase2.current_split_iff_interval_orbit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration),
  TurmiteLean.SequentialRepairing.AgreeOutside T U F →
    ∀ (x : F.CellIn),
      TurmiteLean.LocalSurgery.Split U x.val ↔
        TurmiteLean.Phase2.CurrentIntervalOrbit T F h U
          (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellFirstEntry F x))
          (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellSecondEntry F x))
```

### TurmiteLean.Phase2.current_join_iff_not_interval_orbit

Claim anchors: C21. Kind: theorem.

```lean
TurmiteLean.Phase2.current_join_iff_not_interval_orbit : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration),
  TurmiteLean.SequentialRepairing.AgreeOutside T U F →
    ∀ (x : F.CellIn),
      TurmiteLean.LocalSurgery.Join U x.val ↔
        ¬TurmiteLean.Phase2.CurrentIntervalOrbit T F h U
            (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellFirstEntry F x))
            (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellSecondEntry F x))
```

### TurmiteLean.Phase2.currentNativeOrbitCount

Claim anchors: C21. Kind: def.

```lean
TurmiteLean.Phase2.currentNativeOrbitCount : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) → TurmiteLean.SegmentExtraction.Terminates T F → TurmiteLean.Configuration → Nat
```

### TurmiteLean.Phase2.current_switch_cycle_count

Claim anchors: C21. Kind: theorem.

```lean
TurmiteLean.Phase2.current_switch_cycle_count : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration),
  TurmiteLean.SequentialRepairing.AgreeOutside T U F →
    ∀ (x : F.CellIn),
      TurmiteLean.Phase2.CurrentIntervalOrbit T F h U
            (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellFirstEntry F x))
            (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellSecondEntry F x)) ∧
          TurmiteLean.Phase2.currentNativeOrbitCount T F h (TurmiteLean.SequentialRepairing.toggle U x.val) =
            TurmiteLean.Phase2.currentNativeOrbitCount T F h U + 1 ∨
        ¬TurmiteLean.Phase2.CurrentIntervalOrbit T F h U
              (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellFirstEntry F x))
              (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellSecondEntry F x)) ∧
          TurmiteLean.Phase2.currentNativeOrbitCount T F h (TurmiteLean.SequentialRepairing.toggle U x.val) + 1 =
            TurmiteLean.Phase2.currentNativeOrbitCount T F h U
```

### TurmiteLean.Phase2.current_split_iff_count_increases

Claim anchors: C21. Kind: theorem.

```lean
TurmiteLean.Phase2.current_split_iff_count_increases : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration),
  TurmiteLean.SequentialRepairing.AgreeOutside T U F →
    ∀ (x : F.CellIn),
      TurmiteLean.Phase2.CurrentIntervalOrbit T F h U
          (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellFirstEntry F x))
          (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellSecondEntry F x)) ↔
        TurmiteLean.Phase2.currentNativeOrbitCount T F h (TurmiteLean.SequentialRepairing.toggle U x.val) =
          TurmiteLean.Phase2.currentNativeOrbitCount T F h U + 1
```

### TurmiteLean.Phase2.current_join_iff_count_decreases

Claim anchors: C21. Kind: theorem.

```lean
TurmiteLean.Phase2.current_join_iff_count_decreases : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration),
  TurmiteLean.SequentialRepairing.AgreeOutside T U F →
    ∀ (x : F.CellIn),
      ¬TurmiteLean.Phase2.CurrentIntervalOrbit T F h U
            (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellFirstEntry F x))
            (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellSecondEntry F x)) ↔
        TurmiteLean.Phase2.currentNativeOrbitCount T F h (TurmiteLean.SequentialRepairing.toggle U x.val) + 1 =
          TurmiteLean.Phase2.currentNativeOrbitCount T F h U
```

### TurmiteLean.Phase2.current_stage_cycle_surgery

Claim anchors: C22. Kind: theorem.

```lean
TurmiteLean.Phase2.current_stage_cycle_surgery : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (order : TurmiteLean.SequentialRepairing.Order F)
  (i : Fin order.cells.length),
  TurmiteLean.JoinSplitIdentity.splitAt T order ↑i ∧
      TurmiteLean.Phase2.currentNativeOrbitCount T F h (TurmiteLean.SequentialRepairing.stage T order (↑i + 1)) =
        TurmiteLean.Phase2.currentNativeOrbitCount T F h (TurmiteLean.SequentialRepairing.stage T order ↑i) + 1 ∨
    TurmiteLean.JoinSplitIdentity.joinAt T order ↑i ∧
      TurmiteLean.Phase2.currentNativeOrbitCount T F h (TurmiteLean.SequentialRepairing.stage T order (↑i + 1)) + 1 =
        TurmiteLean.Phase2.currentNativeOrbitCount T F h (TurmiteLean.SequentialRepairing.stage T order ↑i)
```

### TurmiteLean.Phase2.current_stage_cycle_ledger

Claim anchors: C22. Kind: theorem.

```lean
TurmiteLean.Phase2.current_stage_cycle_ledger : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (order : TurmiteLean.SequentialRepairing.Order F) (k : Nat),
  k ≤ order.cells.length →
    TurmiteLean.Phase2.currentNativeOrbitCount T F h (TurmiteLean.SequentialRepairing.stage T order k) +
        TurmiteLean.JoinSplitIdentity.joinCountAt T order k =
      TurmiteLean.Phase2.currentNativeOrbitCount T F h T + TurmiteLean.JoinSplitIdentity.splitCountAt T order k
```

### TurmiteLean.Phase2.current_endpoint_cycle_ledger

Claim anchors: C22. Kind: theorem.

```lean
TurmiteLean.Phase2.current_endpoint_cycle_ledger : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (order : TurmiteLean.SequentialRepairing.Order F),
  TurmiteLean.Phase2.currentNativeOrbitCount T F h (F.switchConfiguration T) +
      TurmiteLean.JoinSplitIdentity.joinCount T order =
    TurmiteLean.Phase2.currentNativeOrbitCount T F h T + TurmiteLean.JoinSplitIdentity.splitCount T order
```

### TurmiteLean.Phase2.current_event_total

Claim anchors: C22. Kind: theorem.

```lean
TurmiteLean.Phase2.current_event_total : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (order : TurmiteLean.SequentialRepairing.Order F),
  TurmiteLean.JoinSplitIdentity.joinCount T order + TurmiteLean.JoinSplitIdentity.splitCount T order = F.size
```

### TurmiteLean.Phase2.current_event_counts_order_independent

Claim anchors: C22. Kind: theorem.

```lean
TurmiteLean.Phase2.current_event_counts_order_independent : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SegmentExtraction.Terminates T F →
    ∀ (a b : TurmiteLean.SequentialRepairing.Order F),
      TurmiteLean.JoinSplitIdentity.joinCount T a = TurmiteLean.JoinSplitIdentity.joinCount T b ∧
        TurmiteLean.JoinSplitIdentity.splitCount T a = TurmiteLean.JoinSplitIdentity.splitCount T b
```

### TurmiteLean.JoinSplitIdentity.endpoint_identity_nat

Claim anchors: C23. Kind: theorem.

```lean
TurmiteLean.JoinSplitIdentity.endpoint_identity_nat : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SegmentExtraction.Terminates T F →
    ∀ (order : TurmiteLean.SequentialRepairing.Order F),
      TurmiteLean.JoinSplitIdentity.finalCount T F + TurmiteLean.JoinSplitIdentity.joinCount T order =
        TurmiteLean.JoinSplitIdentity.initialCount T F + TurmiteLean.JoinSplitIdentity.splitCount T order
```

### TurmiteLean.JoinSplitIdentity.endpoint_identity_int

Claim anchors: C23. Kind: theorem.

```lean
TurmiteLean.JoinSplitIdentity.endpoint_identity_int : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SegmentExtraction.Terminates T F →
    ∀ (order : TurmiteLean.SequentialRepairing.Order F),
      ↑(TurmiteLean.JoinSplitIdentity.joinCount T order) - ↑(TurmiteLean.JoinSplitIdentity.splitCount T order) =
        ↑(TurmiteLean.JoinSplitIdentity.initialCount T F) - ↑(TurmiteLean.JoinSplitIdentity.finalCount T F)
```

### TurmiteLean.JoinSplitIdentity.event_total

Claim anchors: C23. Kind: theorem.

```lean
TurmiteLean.JoinSplitIdentity.event_total : ∀ (T : TurmiteLean.Configuration) {F : TurmiteLean.ExchangedCells}
  (order : TurmiteLean.SequentialRepairing.Order F),
  TurmiteLean.JoinSplitIdentity.joinCount T order + TurmiteLean.JoinSplitIdentity.splitCount T order =
    order.cells.length
```

### TurmiteLean.Phase2.intervalGeometricSegmentBijection

Claim anchors: C24. Kind: def.

```lean
TurmiteLean.Phase2.intervalGeometricSegmentBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Bijection (TurmiteLean.Phase2.Interval T F h) (TurmiteLean.SegmentExtraction.GeometricSegment T F)
```

### TurmiteLean.Phase2.interval_box_exact

Claim anchors: C24. Kind: theorem.

```lean
TurmiteLean.Phase2.interval_box_exact : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.BoundingBox.Exact (TurmiteLean.Phase2.IntervalSupport T F h I) (TurmiteLean.Phase2.intervalBox T F h I)
```

### TurmiteLean.Phase2.interval_empty_support

Claim anchors: C24. Kind: theorem.

```lean
TurmiteLean.Phase2.interval_empty_support : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) {I : TurmiteLean.Phase2.Interval T F h} {p q : F.Port},
  TurmiteLean.SegmentExtraction.FirstReturn T F p q 0 →
    (TurmiteLean.SegmentExtraction.matching T F h).edge p = I →
      ∀ (c : TurmiteLean.Cell), ¬TurmiteLean.Phase2.IntervalSupport T F h I c
```

### TurmiteLean.Phase2.interval_empty_box

Claim anchors: C24. Kind: theorem.

```lean
TurmiteLean.Phase2.interval_empty_box : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) {I : TurmiteLean.Phase2.Interval T F h} {p q : F.Port},
  TurmiteLean.SegmentExtraction.FirstReturn T F p q 0 →
    (TurmiteLean.SegmentExtraction.matching T F h).edge p = I →
      TurmiteLean.Phase2.intervalBox T F h I = TurmiteLean.BoundingBox.empty
```

### TurmiteLean.Phase2.interval_box_orientation

Claim anchors: C24. Kind: theorem.

```lean
TurmiteLean.Phase2.interval_box_orientation : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) {p q : F.Port} {n : Nat},
  TurmiteLean.SegmentExtraction.FirstReturn T F p q n →
    TurmiteLean.Phase2.intervalBox T F h ((TurmiteLean.SegmentExtraction.matching T F h).edge p) =
      TurmiteLean.Phase2.intervalBox T F h ((TurmiteLean.SegmentExtraction.matching T F h).edge q)
```

### TurmiteLean.Phase2.orbit_support_reconstruction

Claim anchors: C25. Kind: theorem.

```lean
TurmiteLean.Phase2.orbit_support_reconstruction : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h)
  (c : TurmiteLean.Cell),
  TurmiteLean.Phase2.OrbitSupport T F h O c ↔
    (F.switchConfiguration T).CurveSupport ((TurmiteLean.Phase2.intervalOrbitReconstructionBijection T F h).toFun O).val
      c
```

### TurmiteLean.Phase2.orbit_exchanged_support_entry

Claim anchors: C25, C26. Kind: theorem.

```lean
TurmiteLean.Phase2.orbit_exchanged_support_entry : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h)
  (c : TurmiteLean.Cell),
  TurmiteLean.Phase2.OrbitExchangedSupport T F h O c ↔
    ∃ I, TurmiteLean.Phase2.InOrbit T F h O I ∧ (TurmiteLean.Phase2.intervalEnd T F h I).val.cell.val = c
```

### TurmiteLean.Phase2.component_entry_at_same_cell

Claim anchors: C25. Kind: theorem.

```lean
TurmiteLean.Phase2.component_entry_at_same_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : F.Port),
  ∃ q,
    (TurmiteLean.GeometricSkeleton.graph T F h).component q.val =
        (TurmiteLean.GeometricSkeleton.graph T F h).component p ∧
      q.val.cell.val = p.cell.val
```

### TurmiteLean.Phase2.orbit_box_exact

Claim anchors: C25. Kind: theorem.

```lean
TurmiteLean.Phase2.orbit_box_exact : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h),
  TurmiteLean.BoundingBox.Exact (TurmiteLean.Phase2.OrbitSupport T F h O) (TurmiteLean.Phase2.orbitBox T F h O)
```

### TurmiteLean.Phase2.orbit_box_curveBox

Claim anchors: C25, C26. Kind: theorem.

```lean
TurmiteLean.Phase2.orbit_box_curveBox : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h),
  TurmiteLean.Phase2.orbitBox T F h O =
    TurmiteLean.BoundingBoxReconstruction.curveBox T F h
      ((TurmiteLean.Phase2.intervalOrbitReconstructionBijection T F h).toFun O)
```

### TurmiteLean.Phase2.orbit_box_skeletonBox

Claim anchors: C25. Kind: theorem.

```lean
TurmiteLean.Phase2.orbit_box_skeletonBox : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h),
  TurmiteLean.Phase2.orbitBox T F h O =
    TurmiteLean.BoundingBoxReconstruction.skeletonBox T F h (TurmiteLean.Phase2.intervalOrbitComponent T F h O)
```

### TurmiteLean.Phase2.orbit_box_on_enumeration

Claim anchors: C25. Kind: theorem.

```lean
TurmiteLean.Phase2.orbit_box_on_enumeration : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h)
  (as bs : List (TurmiteLean.Phase2.Interval T F h)),
  (∀ (I : TurmiteLean.Phase2.Interval T F h), I ∈ as) →
    (∀ (I : TurmiteLean.Phase2.Interval T F h), I ∈ bs) →
      TurmiteLean.Phase2.orbitBoxOn T F h O as = TurmiteLean.Phase2.orbitBoxOn T F h O bs
```

### TurmiteLean.Phase2.orbit_box_extrema

Claim anchors: C27. Kind: theorem.

```lean
TurmiteLean.Phase2.orbit_box_extrema : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h),
  TurmiteLean.BoundingBox.extrema (TurmiteLean.Phase2.orbitBox T F h O) =
    TurmiteLean.BoundingBox.extrema
      (TurmiteLean.BoundingBoxReconstruction.curveBox T F h
        ((TurmiteLean.Phase2.intervalOrbitReconstructionBijection T F h).toFun O))
```

### TurmiteLean.Phase2.physical_local_routing

Claim anchors: C28. Kind: theorem.

```lean
TurmiteLean.Phase2.physical_local_routing : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (a c : TurmiteLean.Phase2.EntryPort F) (b d : F.Port),
  a.val.cell = c.val.cell →
    a ≠ c →
      (TurmiteLean.SequentialRepairing.localMatching T F).mate a.val = b →
        (TurmiteLean.SequentialRepairing.localMatching T F).mate c.val = d →
          TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h a) =
              (TurmiteLean.SegmentExtraction.matching T F h).edge d ∧
            (TurmiteLean.Phase2.intervalStart T F h
                    (TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h a))).val =
                d ∧
              TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h c) =
                  (TurmiteLean.SegmentExtraction.matching T F h).edge b ∧
                (TurmiteLean.Phase2.intervalStart T F h
                      (TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h c))).val =
                  b
```

### TurmiteLean.Phase2.current_successor_formula

Claim anchors: C28. Kind: theorem.

```lean
TurmiteLean.Phase2.current_successor_formula : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h U I =
    (TurmiteLean.SegmentExtraction.matching T F h).edge
      ((TurmiteLean.SequentialRepairing.localMatching U F).mate (TurmiteLean.Phase2.intervalEnd T F h I).val)
```

### TurmiteLean.Phase2.tile_toggle_right

Claim anchors: C32. Kind: theorem.

```lean
TurmiteLean.Phase2.tile_toggle_right : ∀ (t : TurmiteLean.Tile) (a : TurmiteLean.Side),
  t.switch.mate a = t.mate a.opposite
```

### TurmiteLean.Phase2.tile_toggle_left

Claim anchors: C32. Kind: theorem.

```lean
TurmiteLean.Phase2.tile_toggle_left : ∀ (t : TurmiteLean.Tile) (a : TurmiteLean.Side),
  t.switch.mate a = (t.mate a).opposite
```
