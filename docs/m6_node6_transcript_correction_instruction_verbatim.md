# Instruction — node (6) correction: execution-faithful transcript accounting, including prefix failures (verbatim)

Received 2026-10-23 (recorded at 2026-10-23 11:55 BST, from the clock) in the Claude Code session on branch `lean/m6-node6-gamma3-reconstruction-2026-10-23` (head e9fcdba, not pushed). Recorded verbatim before any work began; the baseline and the working tree were confirmed (HEAD e9fcdba0a1aa5580485aecbef56ca04ebd6c11ba, the tree clean apart from the author's pre-existing untracked material, listed unfiltered) and the dedicated correction branch `lean/m6-node6-transcript-correction-2026-10-23` was created immediately before this record.

> Continue in `/Users/liamwelsh/Claude/turmite-lean` from reviewed commit `e9fcdba0a1aa5580485aecbef56ca04ebd6c11ba`.
> Complete a bounded correction milestone: execution-faithful transcript accounting for node (6), including prefix failures.
> The geometry, coverage, budget, closure and actual-history proofs passed review. The issue is that `node6` skips companion tracing when the prefix is incomplete, while `node6Transcript` unconditionally describes `foldSites`. Its current determinism theorem uses that potential fold footprint rather than the executed footprint on every branch.
> Confirm the baseline and working tree, create a dedicated correction branch, and record this commission verbatim with the clock time before implementation.
>
> 1. Preserve the completed mathematics.
>
> Keep existing definitions and theorem statements unchanged. Add an exact executed-transcript API and its proofs.
> Retain `node6Transcript` as a legacy potential companion-fold footprint. Correct its docstring and the correspondence report to state that it agrees with the executed pipeline transcript when the prefix is closed.
> Do not silently continue presenting it as the exact transcript on prefix failures.
>
> 2. Derive the exact transcript from the actual output.
>
> A suitable additive design is an accessor on `Node6Output`:
>
> * `prefixIncomplete`: empty transcript;
> * `companionIncomplete rs`: `SiteReceipt.combined rs`;
> * `replayed bundle rs result`: `SiteReceipt.combined rs`.
>
> Then define the public executed transcript from the actual `node6` output, or an instrumented wrapper returning that output paired with its transcript.
> Prove projection to the unchanged `node6`. The accessor must read the captured receipts and must not invoke another companion fold or any oracle.
>
> 3. Prove exact branch accounting.
>
> Prove:
>
> * every incomplete-prefix branch has an empty executed transcript;
> * on that branch, the output and executed transcript are independent of the oracle and unused companion budgets;
> * with a closed prefix, the executed transcript equals the companion fold’s ordered combined transcript;
> * an incomplete companion fold retains the queries actually made, including those of exhausted receipts;
> * replay contributes no additional queries, whatever its outcome.
>
> Prove lawful rotor-only access and appropriate event bounds for the executed transcript. These operational results must apply to arbitrary records and oracle functions without assuming actual-history correctness.
>
> 4. Prove determinism from the executed footprint.
>
> For fixed record, presentation and budgets, prove that a second oracle agreeing on the first execution’s exact executed transcript produces the same complete node-(6) output and executed transcript.
> Handle prefix failure directly: no oracle-agreement information is required there.
> In the closed-prefix branch, derive equality of receipts from the recorded companion queries, then carry it through the bundle, carrier, budget, replay and output.
> Do not infer equality of hypothetical companion receipts from an empty prefix-failure transcript. Existing unconditional receipt-determinism results may remain stated against the legacy potential fold footprint.
>
> 5. Connect the corrected API to actual returns.
>
> Under the established realisation and presentation hypotheses, prove that prefix reconstruction closes and the executed transcript agrees with the existing fold footprint.
> Lift or restate the necessary node-(6) actual-history correspondence through the new wrapper’s projection. Preserve the existing `AllClosed`, oracle-correctness and propagated-H1 requirements.
> No geometric theorem needs weakening or replacement.
>
> 6. Correct the report and verify.
>
> Update `docs/m6_node6_gamma3_reconstruction_report.md` with a clearly labelled review correction. Distinguish:
>
> * the legacy potential fold footprint;
> * the exact executed transcript;
> * the scope of the old determinism theorem;
> * the new determinism theorem covering failure branches.
>
> Preserve the historical instruction and evidence archive.
> Before any verification write, protect `docs/m6_node6_gamma3_reconstruction_evidence` alongside every earlier archive. Preserve all twenty-three existing parity evidence archives byte for byte. Use a fresh, previously absent destination.
> Run the required Lean builds, statement probes, kernel audit and preservation checks. Run root verification in a scratch copy and compare regenerated outputs byte for byte. Rehearse destination refusals only in scratch replicas.
> Verify the failure-path properties with generic Lean branch theorems. Do not run trajectory tests or generate empirical witnesses.
> Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata, caches and generated files. Preserve every frozen M6 document, plan, tool, run output, transcript and hash list.
> Do not execute validation, simulations, replay on trajectory data, benchmarks, binary-dump inspection, statistic recomputation, trajectory extensions or token creation. Do not start node (7), Addendum 4 or other substantive milestones.
> Write a concise correction report with exact API names, branch laws, determinism assumptions and verification evidence. Commit only explicit authorised paths; do not amend earlier commits or push.
