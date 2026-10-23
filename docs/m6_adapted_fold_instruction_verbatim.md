# Commission — the adapted D-aware completion step integrated into the finite fold (recorded verbatim)

Received and recorded 2026-10-23 22:28 BST, before implementation, on branch `lean/m6-adapted-fold-2026-10-23`
created from the reviewed commit `fb6352c3e6ce7e6a91076901a5bb469adfea2496` (confirmed as HEAD; the unfiltered
working tree showed only the author's pre-existing untracked `backups/` and `docs/postrelease_*` material).

---

Continue in /Users/liamwelsh/Claude/turmite-lean from reviewed commit
fb6352c3e6ce7e6a91076901a5bb469adfea2496.

Complete a bounded Lean milestone integrating the adapted D-aware
completion step into the finite fold, with ordered underlying accounting,
cache provenance, whole-fold determinism and actual-history soundness.

Confirm HEAD and the unfiltered working tree, create a dedicated branch,
and record this commission verbatim with the clock time before
implementation. Preserve unrelated pre-existing material.

1. Instantiate the reviewed finite fold.

Build on AdaptedCompletion, CompletionFoldD and CompletionProvenanceD.

Instantiate foldDX at R′ with rotorAdapter R o R′ and
visAdapter R ov R′. Preserve existing operational definitions and
theorem statements; add wrappers and supporting proofs.

Keep the supplied (context, budget) list in order, including duplicates.
Provide arbitrary-initial-cache and empty-cache entry points.

Prove exact projection to the reviewed fold:
- receipts aligned with the supplied list;
- each receipt’s actual incoming cache;
- raw and completed results, paths, logical transcripts and inputs;
- final cache and ordered combined logical events.

Thread each augmented cache into the next step. Do not independently
restart every context from the initial or empty cache.

Operational definitions must take no start, return index, actual
history, semantic tiling or semantic correctness certificate.

2. Account for the underlying events.

Expose the ordered underlying query/input events for each receipt and
for the whole fold.

Prove that whole-fold underlying accounting is both:
- the concatenation of the individual adapted completion footprints at
  their actual incoming caches;
- the translation of the fold’s captured combined logical events.

Add the general append and completed-event determinism lemmas needed
for these equalities.

Derive logical-answer provenance for every receipt from its execution.
Do not assume provenance or equality of request lists in the final
fold theorem.

Preserve parity-input events, their values and their positions.
Keep logical T_{i+2} requests separate from underlying T_i questions.

Retain all questions made by exhausted receipts and continue according
to the reviewed fold’s behaviour. Do not introduce a new stopping rule
or silently discard later receipts.

No second fold or trace may be executed merely to reconstruct accounting.

3. Prove domains and bounds.

Every underlying rotor question must remain outside ORIGINAL
R.Material, and every underlying visitedness question outside ORIGINAL
R.erase.NDom.

Prove the underlying event count is at most the logical event count,
then inherit the reviewed fold bound. Preserve normalisation costs and
questions made at zero fuel.

Handle empty lists and repeated contexts explicitly. Count events,
rather than distinct cells. Make no memoisation or savings claim.

Prove that the external-input sequence is exactly the reviewed fold’s
request/input sequence, with no invented or omitted inputs.

4. Prove whole-fold footprint determinism.

For fixed R, R′, supplied items and initial cache, derive equality from
agreement on the FIRST fold’s underlying query/input events.

Proceed through the fold in order:
- derive agreement at the first step’s logical queries;
- obtain equal completed results and underlying events;
- derive the same cache for the next step;
- establish the corresponding tail execution;
- conclude equal receipts, requests, final cache, logical events and
  underlying events.

Do not assume equality of successive caches or adaptive request lists.
Require answer-function agreement only on parity inputs actually emitted.

For an authentic handed state, first derive equal upstream assembly
outputs using the reviewed preservation/determinism results. Then apply
the adapted-fold theorem to the resulting equal state and payload.

5. Lift cache provenance and request uniqueness.

Reuse the reviewed ProvDX and empty-cache provenance results.

Prove that cache hits are explained by initial entries or strictly
earlier receipts, with the correct prefix bound. Keep core, E, D and
external-input roots distinct.

A D root must retain its recorded state, AxisEnd witness and label zero.
External answers remain external-input roots.

Preserve the restriction of insertions to recorded keys. Empty-cache
provenance must eliminate initial roots without inventing semantic
soundness for arbitrary supplied labels.

Lift the reviewed geometric request-distinctness theorem at T_{i+2}:
requests at distinct receipt positions concern distinct components.
Preserve its weaker hypotheses; do not add answer correctness merely
to prove geometric distinctness.

Scope this result to one fold at one fixed return. Defer mirror-pair
compression and all cross-stage or cross-return sharing claims.

6. Prove actual-history correctness and conditional completeness.

Keep the original σ₀ and absolute index i+2 throughout.

Under the precise inherited hypotheses, prove:
- every receipt’s incoming and outgoing caches are sound at i+2;
- the final cache is sound and has entry keys;
- every returned raw label is the corresponding historyParity at i+2;
- every resolved decision uses kind.bitOf exactly once.

Require ValidContext at i+2 for supplied contexts and cache soundness
at i+2 for a nonempty initial cache. Provide empty-cache corollaries.
Do not transfer cache soundness from index i.

Scope AnswersCorrectOn to the requests the fold actually emits.

Keep successful-value soundness separate from completeness. Under the
precise per-item period/budget premise, prove every receipt receives a
value and its decision is correct. Without it, exhaustion stays explicit.

If a completion flag is exposed, it must check returned-value
availability. A processed constructor or one closed trace does not
certify completion of the whole fold.

Provide authentic hand-off corollaries deriving R′ realisation through
handoff_actual or handoff_realises, retaining the full upstream premises.
Do not assume the desired hand-off correctness.

7. Preserve the bounded scope.

Stop after adapted finite-fold integration and provenance.

Defer schedule construction and vector transport through the adapters,
automatic next-stage contexts, a second full pipeline, arbitrary
iteration, joint cache/vector integration, automatic budgets,
executable extraction, residual elimination and Addendum 4.

The adapters retain the original record and original external oracles.
Do not infer autonomy of R′ or fixed-domain closure.

8. Verify, preserve and report.

Before any verification write, protect
docs/m6_adapted_tracer_evidence
alongside every earlier archive. Preserve all thirty-two existing parity
evidence archives byte for byte.

Use a fresh, previously absent evidence destination. Run required
builds, statement probes, kernel audit and preservation checks.
Preserve all 2,938 existing named signatures and all 5,627 existing
kernel dependency records exactly.

Rehearse destination refusals only in scratch replicas. Run root
verification in a scratch copy and compare regenerated outputs byte
for byte. Report failures, changes and reruns honestly.

Write a concise correspondence report covering receipt alignment,
cache threading, ordered translation, prefix provenance, request
distinctness, footprint determinism, timestamps, assumptions by theorem
and remaining schedule/vector integration gaps.

Treat /Users/liamwelsh/Claude/vant-hunts and
/Users/liamwelsh/Claude/Turmites as strictly read-only, including Git
metadata, caches and generated files. Preserve every frozen M6 document,
plan, tool, run output, transcript and hash list.

No validation, simulation, trajectory replay, empirical witnesses,
binary-dump inspection, statistic recomputation, benchmarks, trajectory
extension or token creation. Generic Lean proofs and verification builds
are authorised.

Commit only explicit authorised paths. Do not amend earlier commits
or push.
