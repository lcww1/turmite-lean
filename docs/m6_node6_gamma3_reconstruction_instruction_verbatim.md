# Instruction — M6 node (6): reconstruction of Γ_{i+3}, its registered arcs and pass counts from the completed node-(5) geometry and F_{i+2} (verbatim)

Received 2026-10-23 (recorded at 2026-10-23 11:25 BST, from the clock) in the Claude Code session on branch `lean/m6-node5-companion-tracing-2026-10-23` (head 1a41da5, not pushed). Recorded verbatim before any work began; the baseline and the working tree were confirmed (HEAD 1a41da59e59197fafb1d490442a485309253feaa, the tree clean apart from the author's pre-existing untracked material, listed unfiltered) and the dedicated branch `lean/m6-node6-gamma3-reconstruction-2026-10-23` was created immediately before this record.

> Continue in `/Users/liamwelsh/Claude/turmite-lean` from reviewed commit `1a41da59e59197fafb1d490442a485309253feaa`.
> Begin the next Lean milestone: M6 node (6)—reconstruction of Γ_{i+3}, its registered arcs and pass counts from the completed node-(5) geometry and F_{i+2}, with no additional oracle queries.
> Confirm the baseline and working tree, create a dedicated branch, and record this commission verbatim with the clock time before implementation. Read applicable repository instructions, the frozen dependency graph and the relevant correspondence reports.
> Preserve all completed definitions and theorem statements. Add small modules and reuse existing helpers where their types fit.
>
> 1. Prepare a finite geometry bundle from completed prior work.
>
> Use the reconstructed Γ_{i+2} arcs, the completed node-(5) companion arcs, and the already reconstructed F_{i+2}.
> Construct a finite carrier of their cells directly from those finite lists. Handle duplicates explicitly.
> The replay helper must accept captured data and must have no oracle argument. Do not recover fresh geometry by calling `rotorLookup2`, `lookupTile2Q` or an oracle during replay.
> Keep provenance explicit. Actual-history soundness must require that the companion receipts came from the reviewed node-(5) execution, or derive them through a public pipeline that runs node (5). Arbitrary receipts tagged `closed` are not sufficient evidence of authenticity.
> Propagate an incomplete prefix or an exhausted companion receipt as an incomplete preparation. Do not silently treat partial companion geometry as the complete carrier for Γ_{i+3}.
>
> 2. Recover the T_{i+3} tiles from captured T_{i+2} geometry.
>
> Recover the T_{i+2} tile at each carrier cell from a recorded tile or stored arc. Prove compatibility wherever origin and companion data overlap, including cells carrying different arcs of the same tile.
> Then switch that tile exactly on the reconstructed F_{i+2}. Prove this gives the actual T_{i+3} tile on the carrier.
> Use only F_{i+2}. The construction must not depend on σ_{i+3} parity, F_{i+3}, a decision answer or any target-state field.
> Make missing-geometry behaviour explicit for arbitrary input bundles. Derive compatibility and availability for genuine completed node-(5) outputs rather than assuming them as unexplained semantic premises.
>
> 3. Reconstruct the next origin curve with a derived budget.
>
> Start from the existing census `axisEdge` and traverse the recovered T_{i+3} geometry.
> Derive an explicit sufficient budget from the finite carrier. Reuse the two-directed-states-per-cell argument where appropriate. A conservative proved bound is acceptable.
> The future curve’s period belongs in proofs only. It must not be supplied to the operational construction.
> Closure must be a positive return to the initial directed state. A revisit of its cell through the other arc must continue. Record each traversed arc once and exclude the repeated closing arrival.
> Provide explicit closed, exhausted and missing/out-of-domain outcomes. Prove path provenance, step and entry invariants, fuel accounting and stability of closed results under larger fuel.
> The new budget is derived from completed companion geometry. It does not select node-(5) budgets or establish a bound from the original stored-state size.
>
> 4. Prove confinement, termination and exact coverage.
>
> Use `gamma3_cells_covered` and the exact companion aggregate theorem to show every cell of the actual Γ_{i+3} lies in the prepared carrier.
> Prove the local replay step agrees with the actual T_{i+3} frozen step throughout that curve. Derive that no geometry/domain failure occurs there.
> Prove the carrier-derived budget suffices and the successful path is exactly the first directed period of Γ_{i+3}, with complete entry coverage and no premature repetition.
> The semantic assumptions should include the existing realising record, block-aligned start, correct restricted T_i rotor oracle, valid old-domain presentation and completed node-(5) execution. Derive later finiteness and required H1 facts from the established programme.
> Do not introduce oddness or reflection invariance where the proof does not use them. Retain the propagated H1 dependencies inherited through F_{i+2} and site construction.
>
> 5. Produce registered arcs and pass counts.
>
> Construct the registered T_{i+3} arcs from captured replay geometry. Prove exact agreement with
> `arcsOf (tiling (lapIter (i+3) σ₀)) (OnGamma (lapIter (i+3) σ₀))`.
> Count one visit per directed entry state, hence one per traversed tile arc. Prove the resulting count equals `visitCount (lapIter (i+3) σ₀)` on every cell, including zero outside the curve.
> Keep half-edge representatives, physical edges, tile arcs and cells distinct. A doubly passed cell contributes two.
> State the geometry and count results against the actual walker state at T_{i+3} through the existing return bridge.
> Leave σ_{i+3} parity and F_{i+3} for the next milestone.
>
> 6. Prove replay and pipeline determinism with honest footprint accounting.
>
> Prove replay is determined by its finite captured bundle and contributes no external queries.
> For the public pipeline, carry forward the node-(5) transcript. Prove that agreement on the first node-(5) execution’s recorded rotor answers yields identical receipts, prepared geometry, carrier, derived budget and replay result.
> Derive these equalities in order. Do not assume equality of the prepared carrier or identify dependent indices before proving the required data equality.
> Keep the original oracle domain outside `R.Material`; constructing a larger carrier does not redefine that domain.
> Prove suitable invariance under harmless duplicate removal or changes of finite presentation. Distinguish equality of mathematical arc/count outputs from equality of receipt order.
> Do not claim the stored record alone determines Γ_{i+3}: the captured node-(5) fresh geometry remains part of the interface. The new claim is that node (6) needs no further external information after preparation.
>
> 7. Preserve scope, verify and report.
>
> Defer nodes (7)–(11), automatic decision-context generation, operational mirror caching, executable extraction, further residual elimination and the complete transducer.
> Before any verification write, protect `docs/m6_node5_companion_tracing_evidence` alongside every earlier archive. Preserve all twenty-two existing parity evidence archives byte for byte. Use a fresh, previously absent evidence destination.
> Rehearse destination refusals only in scratch replicas. Run required builds, statement probes, kernel-axiom audit and preservation checks. Run verification that regenerates historical root outputs in a scratch copy and compare them byte for byte. Report compiled-module and scanned-source counts separately.
> Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata, caches and generated files. Preserve every frozen M6 document, plan, tool, run output, transcript and hash list.
> Do not execute validation, simulations, replay on trajectory data, witness generation, benchmarks, binary-dump inspection, statistic recomputation, trajectory extensions or token creation. Do not start Addendum 4.
> Write a correspondence report giving the finite bundle, provenance requirements, tile reconciliation, failure gates, budget and closure conventions, exact coverage and counts, actual-history assumptions, footprint accounting, verification evidence and remaining gaps.
> Commit only explicit authorised paths. Do not amend earlier commits or push. If a substantive obstruction appears, preserve a compiling partial result and report it without silently strengthening the assumptions.
