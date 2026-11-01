# Commission — finite adapter chains, ordered translation to the original oracles, and the authentic second hand-off (recorded verbatim)

Received and recorded 2026-11-01 09:21 GMT, before implementation, on branch `lean/m6-adapter-chains-2026-11-01`
created from the reviewed commit 8ac5af3acf57496b97f0c27d28c1207f69c6da20 (confirmed as HEAD on branch
`lean/m6-input-packets-2026-10-31`; the unfiltered working tree showed only the author's pre-existing untracked
`backups/` and `docs/postrelease_*` material; `docs/m6_adapter_chains_evidence` did not exist).

---

Continue in /Users/liamwelsh/Claude/turmite-lean from reviewed commit
8ac5af3acf57496b97f0c27d28c1207f69c6da20.

Complete a bounded Lean milestone for finite adapter chains, ordered
translation of their query footprints to the original oracles, and the
authentic second hand-off after the reviewed two-stage packet run.

The input-packets milestone has passed review. Preserve its definitions,
theorem statements and evidence.

This commission authorises arbitrary finite adapter depth as a generic
construction, and a second hand-off of the actual R″ produced at i+4.
It does not authorise a third pipeline stage or a general pipeline
iteration runner.

Confirm HEAD and the unfiltered working tree, create a dedicated branch,
and record this commission verbatim with the clock time before
implementation. Preserve unrelated pre-existing material.

1. Define finite chains of the reviewed adapters.

Represent a finite sequence of stored records beginning at the original
record R₀, with successive restricted rotor and visitedness oracles
obtained by the existing rotorAdapter and visAdapter.

Operational definitions must contain no σ₀, return index, actual history,
semantic correctness certificate or supplied-input callback.

Keep the original external oracles and every intermediate record explicit.
Do not replace several two-lap adapters with one direct adapter unless
that replacement is separately justified.

Handle zero depth and one depth explicitly. Prove the one-depth
construction agrees with the reviewed re-entry adapters.

2. Define ordered translation through the whole chain.

Translate lawful requests and event lists at the terminal record back
through every adapter level to the original oracles.

Preserve:
- query order and repeated queries;
- input-event values and their positions;
- stage and phase boundaries when supplied by the caller;
- questions retained before failures;
- queries answered internally without any original-oracle question.

Use the reviewed single-level translation. Do not rerun a pipeline to
construct its accounting.

Prove lawfulness at every intermediate level and at the original record.
Derive answer provenance for the translated questions from the adapter
operations themselves.

Prove identity, one-link reduction and chain-concatenation laws, with
translation order stated explicitly. Prove that translation distributes
over ordered concatenation and does not increase event-list length.

Provide correspondence with a finite evaluator of the nested adapter
calls, rather than defining execution faithfulness as an assumption.

3. Prove footprint determinism through a fixed record chain.

For two original oracle pairs and the same record chain, agreement on the
first execution’s flattened original-oracle footprint must imply
agreement on the terminal logical answers and equality of the translated
footprint.

Derive agreement successively through the levels. Do not assume equality
of intermediate oracle functions or agreement at unqueried cells.

Where a generic event-list lemma needs logical-answer provenance, state
that premise explicitly and derive it when applying the lemma to an
actual stageRun.

Lift the result to the generic packet-stage observation using
stageRun_det and the same finite packet. Cover packet-shape failures,
pipeline stops and completed outcomes.

This is a generic lifting theorem; do not construct or execute a third
stage after the concrete two-stage composition.

4. Prove actual-history correctness and timestamps.

For a chain whose intermediate records realise the appropriate returns
of one original trajectory, derive correctness of its terminal oracles
at absolute index i + 2k.

State precisely which intermediate RealisesArcs hypotheses each generic
result needs. Keep them separate from the operational chain definition.

Preserve the original σ₀ and visited history. Never reset visitedness or
crossing counts at an intermediate return.

Distinguish terminal logical answers from original-oracle answers.
For a question that reaches the root, prove the required timestamp
reconciliation through the levels it traversed. A question answered
internally need not appear in the root footprint.

These results concern oracle answers. Preparation zeros remain
bookkeeping, and residual parity coordinates still need their own
schedule-scoped correctness premises.

5. Construct the authentic second hand-off.

From a successful reviewed twoStagePackets execution, extract its actual
first and second payloads and availability proofs.

Construct the hand-off of R″ using:
- its own nextPresentation;
- the nested adapters R″ → R′ → R₀;
- the original external oracles.

Derive R′ and R″ realisation from the reviewed successful-composition
theorem and its exact hypotheses. Do not assume the desired intermediate
or final realisation in the authentic corollary.

Prove that the new presentation presents R″ and that its restricted
oracles are correct at T_{i+4}. State oddness and any other inherited
hypotheses explicitly.

Instantiate the two-link translation and timestamp results at this
authentic hand-off. Hand-off construction itself adds no query.

Derive equal observable hand-off data under the reviewed two-stage
footprint agreement. Do not claim equality of retained oracle closures.

Stop here: no third pipeline stage and no new packet population.

6. Preserve the distinction between generic chains and iteration.

The generic chain theorems may assume correctly timed intermediate
records. The authentic two-stage corollaries must derive those records’
correctness from the actual produced outputs.

Do not claim that this milestone proves arbitrary pipeline iteration,
automatic completion, autonomous stored-state evolution, fixed-domain
closure or elimination of residual inputs.

Do not introduce joint caches or vectors, automatic budgets, executable
extraction, residual-elimination claims or Addendum 4.

7. Verify and report.

Before any verification write, protect docs/m6_input_packets_evidence
alongside every earlier archive. Preserve all 36 existing parity
evidence archives byte for byte.

Preserve all 3,581 existing named signatures and all 6,680 existing
kernel dependency records exactly. Use a fresh, previously absent
evidence destination.

Run required builds, statement probes, kernel audits and preservation
checks. Rehearse destination refusals only in scratch replicas. Run root
verification in a scratch copy and compare regenerated outputs byte for
byte. Report failures, fixes and reruns honestly.

No sorry, admit, new axioms, native_decide or equivalent proof shortcuts.

Write a correspondence report separating:
- generic adapter-chain definitions and hypotheses;
- ordered accounting and determinism;
- absolute-history correctness;
- the authentic second hand-off;
- the remaining obligations for finite packet-driven iteration.

Treat /Users/liamwelsh/Claude/vant-hunts and
/Users/liamwelsh/Claude/Turmites as strictly read-only, including Git
metadata, caches and generated files. Preserve every frozen M6 document,
plan, tool, run output, transcript and hash list.

No empirical validation, simulation, trajectory replay, witness runs,
binary-dump inspection, statistic recomputation, benchmarks, trajectory
extension or token creation. Generic Lean proofs and verification builds
are authorised.

Commit only explicit authorised paths. Do not amend earlier commits
or push.
