# Instruction — M6 node (7): automatic decision-context generation and conditional recovery of σ_{i+3} mod 2 on the reconstructed Γ_{i+3} (verbatim)

Received 2026-10-23 (recorded at 2026-10-23 12:18 BST, from the clock) in the Claude Code session on branch `lean/m6-node6-transcript-correction-2026-10-23` (head 0aac629, not pushed). Recorded verbatim before any work began; the baseline and the working tree were confirmed (HEAD 0aac6293419a16113208af2fa22accaa9c0f63cf, the tree clean apart from the author's pre-existing untracked material, listed unfiltered) and the dedicated branch `lean/m6-node7-decision-contexts-2026-10-23` was created immediately before this record.

> Continue in /Users/liamwelsh/Claude/turmite-lean from reviewed commit
> 0aac6293419a16113208af2fa22accaa9c0f63cf.
>
> Complete a bounded Lean milestone for M6 node (7): automatic decision-context generation and conditional recovery of σ_{i+3} mod 2 on the reconstructed Γ_{i+3}.
>
> Confirm HEAD and the unfiltered working tree, create a dedicated branch, and record this commission verbatim with the clock time before implementation. Preserve pre-existing unrelated material.
>
> 1. Carry forward the review correction.
>
> The node-(6) executed-transcript proofs passed review.
>
> Correct “agrees with the executed transcript exactly when the prefix is closed” to “agrees with the executed transcript when the prefix is closed” wherever introduced in the current docstrings and correspondence reports. node6Executed_eq_legacy proves a sufficient condition, not a converse.
>
> Record this wording correction in the new milestone report. Preserve historical instructions and evidence archives. Do not change any existing definition or theorem statement.
>
> 2. Generate node-(7) contexts from captured data.
>
> Build on Gamma3Transcript, the reviewed prefix reconstruction, and the actual node-(6) output.
>
> Generate a finite ordered list of DecisionContext values from the captured Γ_{i+3} replay, the reconstructed Γ_{i+2} path and the stored record. Operational definitions must not take σ₀, the return index, actual history, semantic tilings or validity certificates as inputs.
>
> A generated context must have:
> - kind node7;
> - a cell passed once by the captured Γ_{i+3} replay;
> - no occurrence on the reconstructed Γ_{i+2};
> - no membership in the record’s K2 domain;
> - the deterministic entry representative of the other arc, selected from the replayed role entry using the existing entry-orientation machinery.
>
> Reuse otherEntry where appropriate. Derive the role-side and other-arc facts from the recorded replay; do not choose a semantic witness from actual history inside the operational definition.
>
> Prove provenance, exact membership characterisations, coverage and uniqueness by decision cell, including the empty list. Prove that generated contexts have entry starts.
>
> Under the established actual-return hypotheses, derive:
> - every generated context is ValidContext;
> - every semantic Node7Domain cell is represented exactly once;
> - the selected arc is the correct other arc at T_{i+3}, and, by untouchedness, at T_i.
>
> Do not assume context validity or domain coverage as input hypotheses to the final correspondence theorem.
>
> 3. Assemble the known parity branches.
>
> Define a partial parity result on the captured Γ_{i+3} cells using finite captured data and the existing state-only parity recovery.
>
> Handle the registered cases explicitly:
> - a doubly passed Γ_{i+3} cell has parity zero by H1;
> - on Γ_{i+2}, update recovered σ_{i+2} parity by the Γ_{i+2} pass count, modulo two;
> - off Γ_{i+2} but within K2, recovered σ_{i+2} parity is unchanged by lap i+2;
> - the remaining singly passed cells use the generated node-(7) contexts.
>
> Prove this partition exhaustive at actual returns. In particular, derive Γ_{i+2} ⊆ K2 rather than assuming that an off-K2 cell is off Γ_{i+2}.
>
> Do not request residual parity for doubly passed Γ_{i+3} cells. Missing recovery, incomplete tracing and inconsistent input branches must remain explicit; do not substitute zero.
>
> Limit the claimed parity output domain to Γ_{i+3}. No full-field recovery claim.
>
> 4. Connect the generated contexts to the existing parity interface.
>
> Reuse the reviewed D-aware completion, request schedule, vector interface and mirror compression. Do not redesign the tracer, cache or compression.
>
> Supply trace budgets by position in the generated context list. Prove alignment of budgets, contexts, receipts and returned values; handle empty lists and dependent Fin indices explicitly.
>
> Instantiate the existing soundness and conditional-completeness results with validity derived by the context factory.
>
> The external compressed coordinates remain crossing-parity labels of T_i curves. They are not per-cell target-parity answers. Preserve representative correctness, coordinate transport and the distinction between scheduled request events and compressed coordinates. Do not claim fewer request events or measured savings.
>
> Keep inadequate-fuel outcomes explicit. Automatic trace-budget generation is deferred; any completeness result must retain its precise adequate-budget premise.
>
> 5. Preserve execution-faithful accounting and domains.
>
> Consume the node6Q output and its executed transcript.
>
> Distinguish:
> - prefix failure;
> - incomplete companions;
> - a replayed output whose replay is exhausted or missing geometry;
> - a closed replay ready for node (7).
>
> The replayed constructor alone does not establish closure. Generate decision tasks only after checking the replay outcome.
>
> A failure before parity processing must not construct a parity schedule or invoke parity tracing. Retain node-(5) queries already captured before a later failure.
>
> The context factory and known-parity branches add no oracle queries. Geometry queries remain outside the ORIGINAL R.Material; visitedness queries remain outside the ORIGINAL R.erase.NDom. Newly captured geometry must not silently enlarge those domains.
>
> If constructing the compressed schedule performs the dummy preparation fold, expose its query footprint separately from the completed fold’s footprint. Distinguish dummy bookkeeping inputs from actual external residual inputs. Do not hide preparation work or describe its inputs as measured residual requests.
>
> Derive any public transcript from the branches and receipts actually produced, including failures. Prove lawful access, inherited event bounds and footprint determinism. Derive equal node-(6) outputs before transporting the generated contexts, budgets, schedule or vector.
>
> 6. Prove actual-history correctness with exact assumptions.
>
> For context generation and known parity branches, retain the established realisation, block alignment, presentation, correct rotor oracle and completed companion-fold hypotheses wherever required.
>
> For the D-aware compressed parity integration, retain odd return index, reflection invariance, correct visitedness, representative-label correctness and adequate trace budgets wherever used. State these separately; do not present BlockAligned as merely a finiteness assumption, since it also supplies propagated H1.
>
> Prove conditional completeness and correctness of the assembled parity on every Γ_{i+3} cell, and restate the result at the actual walker return through the existing return-time bridge.
>
> History, future symbols, target parities and semantic context validity belong in theorem statements and proofs, not operational inputs. No desired output may be encoded as an assumption.
>
> 7. Verify, preserve and report.
>
> Before any verification write, protect
> docs/m6_node6_transcript_correction_evidence
> alongside every previous archive. Preserve all twenty-four existing parity evidence archives byte for byte.
>
> Use a fresh, previously absent evidence destination. Run the required builds, statement probes, kernel audit and preservation checks. Preserve all existing 1,950 named signatures and 3,968 kernel dependency records. Rehearse destination refusals only in scratch replicas. Run root verification in a scratch copy and compare regenerated outputs byte for byte. Report failures and reruns honestly.
>
> Write a concise correspondence report covering:
> - operational inputs and branch gates;
> - generated-context membership, uniqueness and validity;
> - parity cases and their exact times;
> - indexing, query domains and executed footprints;
> - assumptions by theorem;
> - conditional completeness and remaining gaps.
>
> Treat /Users/liamwelsh/Claude/vant-hunts and
> /Users/liamwelsh/Claude/Turmites as strictly read-only, including Git metadata, caches and generated files. Preserve every frozen M6 document, plan, tool, run output, transcript and hash list.
>
> No validation, simulation, trajectory replay, empirical witness generation, binary-dump inspection, statistic recomputation, benchmarks, trajectory extension or token creation. Generic Lean branch proofs and verification builds are authorised.
>
> Stop after this node-(7) milestone. Do not begin node (8), further companion/fossil reconstruction, executable extraction, the complete transducer, new residual-elimination claims or Addendum 4.
>
> Commit only explicit authorised paths. Do not amend earlier commits or push.
