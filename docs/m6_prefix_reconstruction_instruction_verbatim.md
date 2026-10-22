# Instruction — state-only reconstruction of the M6 prefix: Γ_{i+2}, its pass counts, its symbol parities, F_{i+2}, and the lap-(i+2) sites with their other arcs (verbatim)

Received 2026-10-22 (recorded at 2026-10-22 23:25 BST, the clock time of the recording) in the Claude Code session on branch `lean/mirror-orbit-compression-2026-10-22` (head ae1ffb3, pushed earlier this evening on the author's instruction). Recorded verbatim before any work began; the baseline and the working tree were confirmed (HEAD ae1ffb39f208fecf495ffdbe046a917d1b6a2b8a, the tree clean apart from the author's pre-existing untracked material) and the dedicated branch `lean/m6-prefix-reconstruction-2026-10-22` was created from the reviewed baseline immediately before this record.

> Continue in `/Users/liamwelsh/Claude/turmite-lean` from reviewed commit `ae1ffb39f208fecf495ffdbe046a917d1b6a2b8a`.
> Begin the next Lean milestone: state-only reconstruction of the M6 prefix—Γ_{i+2}, its pass counts, its symbol parities, F_{i+2}, and the lap-(i+2) sites with their other arcs.
> This is nodes (1)–(4) of the frozen `M6_DEPENDENCY_GRAPH.md`. It is a bounded step toward generating the later decision contexts. Do not attempt the complete transducer.
> Confirm the baseline and working tree, create a dedicated branch, and record this commission verbatim with the clock time before implementation. Read applicable repository instructions and relevant correspondence reports.
>
> 1. Preserve the completed foundation.
>
> Keep all existing definitions and theorem statements unchanged, including the D tracer, completion, fold, provenance, schedules, vector interface and mirror compression.
> Add small new modules and a finite presentation wrapper where needed. Reuse the existing stored-arc recovery, parity recovery, confinement, period, itinerary and actual-return theorems.
> Operational definitions must take stored data and finite presentation data only. They must not take σ₀, a return index, actual history, future tilings, a precomputed target curve or its period.
> No external geometry, visitedness or parity oracle is needed for this prefix. Stored π remains available only on its existing domain. Do not apply blank or axis shortcuts.
>
> 2. Supply a finite presentation of the relevant old stored domain.
>
> The traversal is confined to
> cells(Γ_{i+1}) ∪ cells(Φ_i),
> represented by `R.arcs1` and `R.arcsFos`.
> Define any finite cell-list presentation and its correctness relation entirely from these stored fields. Prove every realising record from a block-aligned start admits such a presentation, using existing finiteness results and any necessary finite-union lemmas.
> Do not leave finiteness of the stored fossils or completeness of the presentation as an unexplained assumption in the actual-return corollary. Do not choose presentation data from the future curve.
> Derive an explicit sufficient traversal budget from the finite old-domain presentation. A conservative bound is acceptable if proved. The future curve’s period may appear in intermediate proof arguments, but must not be a supplied operational budget or an unproved termination premise.
> Handle ordering and duplicates explicitly.
>
> 3. Construct the next origin curve from stored geometry.
>
> Start from the existing census `axisEdge`. Use the T_{i+2} rotor recovered from the stored record, with the existing time reconciliation through F0 and F1.
> Define a bounded traversal with explicit closed, exhausted and missing-geometry/domain-failure outcomes. There must be no fallback oracle or arbitrary replacement tile.
> Closure means a positive return to the initial directed state. Revisiting a cell through its other arc must not close the traversal. Record each traversed arc once; exclude the repeated closing state from the recorded period.
> Prove the exact directed-prefix and step invariants, entry status, recorded-state provenance and fuel accounting.
> At an actual return, derive confinement from the existing segment/confinement theorem. Prove all required geometry is available from the stored record, no domain failure occurs, and the presentation-derived budget suffices.
> Prove the successful path is exactly the first directed period of Γ_{i+2}, with no premature repetition and complete arc coverage.
>
> 4. Recover pass counts and parity, then the exchange set.
>
> From the successful path, produce finite stored arcs and cell pass counts. Prove their correspondence with the registered arcs of Γ_{i+2} and `visitCount (lapIter (i+2) σ₀)`.
> Count one traversal per tile arc. Distinguish directed entry states, tile arcs, physical edges and cells; a doubly passed cell must contribute two.
> Use the existing `recoverParity2 R.erase` on the reconstructed curve. Derive that every curve cell lies in its recovery domain. Prove the recovered value is the actual symbol parity at T_{i+2}.
> Construct F_{i+2} using the proved count/parity rule. State the global rule with the curve-membership restriction explicit—for example, count two, or count one with odd parity—so an unvisited cell with count zero cannot enter the exchange set.
> Prove exact agreement with `Exchanged (lapIter (i+2) σ₀)`, including outside the reconstructed curve.
>
> 5. Construct the sites and their other arcs.
>
> Produce the singly passed exchanged cells and a deterministic entry representative of each cell’s other T_{i+2} arc.
> Prove soundness and completeness for the existing lap-(i+2) site definition: every returned site is singly passed and exchanged, its selected arc is off Γ_{i+2}, and every site is represented.
> Use only reconstructed path information and recovered local geometry. No companion traversal, future Γ_{i+3}, decision parity or crossing label may enter this construction.
> Make duplicate handling and the selected representative convention explicit.
>
> 6. Connect the complete prefix to actual history and extensionality.
>
> Under `RealisesArcs R σ₀ i` and the existing block-aligned-start hypotheses, prove the combined output agrees with the actual return geometry, counts, parities and exchange set at T_{i+2}, using the established walker/return bridge.
> Derive later finiteness and H1 facts from the existing induction results rather than adding them as independent assumptions.
> State whether oddness is needed by each theorem. Do not require reflection invariance for a result whose proof does not use it.
> Prove successful mathematical outputs are independent of presentation ordering, harmless duplicates and larger sufficient fuel, with any necessary qualifications explicit. Two actual returns realising the same stored record should receive the same reconstructed prefix.
> Document that this prefix makes no external oracle queries. Distinguish finite stored-data access from a claim of executable extraction.
>
> 7. Verify, preserve and report.
>
> Before any verification write, protect `docs/mirror_orbit_compression_evidence` alongside every earlier archive. Preserve all twenty existing parity evidence archives byte for byte. Use a fresh, previously absent evidence destination.
> Rehearse destination refusals only in scratch replicas. Run required Lean builds, statement probes, kernel-axiom audit and preservation checks. Run verification that regenerates historical root outputs in a scratch copy and compare them byte for byte.
> Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata, caches and generated files. Preserve all frozen M6 documents, plan, tool, run outputs, transcript and hash lists.
> Do not execute validation, simulations, replay, witness generation, benchmarks, binary-dump inspection, statistic recomputation, trajectory extensions or token creation. Do not start Addendum 4.
> Defer companion tracing at node (5), Γ_{i+3}, automatic node-(7)/(11) contexts, operational mirror caching, executable extraction and the complete transducer. Make no claim of residual elimination, necessity on R, state closure or asymptotic behaviour.
> Write a correspondence report with exact APIs and assumptions, the finite-presentation and budget arguments, closure and counting conventions, actual-history correspondence, verification evidence and remaining gaps.
> Commit only explicit authorised paths. Do not amend earlier commits or push. If a substantive obstruction appears, preserve a compiling partial result and report it without silently strengthening the assumptions.
