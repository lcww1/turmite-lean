# Instruction — certified mirror-orbit compression of the D-aware finite parity-input vector (verbatim)

Received 2026-10-22 (recorded at 2026-10-22 22:42 BST, the clock time of the recording) in the Claude Code session on branch `lean/anchor-d-completion-2026-10-22` (head 318ede3). Recorded verbatim before any work began; the baseline and the working tree were confirmed (HEAD 318ede3fd66524a7d6d31bdc3b9e544e602cde34, the tree clean apart from the author's pre-existing untracked material) and the dedicated branch `lean/mirror-orbit-compression-2026-10-22` was created from the reviewed baseline immediately before this record.

> Continue in `/Users/liamwelsh/Claude/turmite-lean` from reviewed commit `318ede3fd66524a7d6d31bdc3b9e544e602cde34`.
> Begin the next Lean milestone: certified mirror-orbit compression of the D-aware finite parity-input vector.
> Confirm the baseline and working tree, create a dedicated branch, and record this commission verbatim with the clock time before implementation. Read the applicable repository instructions and correspondence reports.
> The objective is one supplied vector coordinate per represented mirror orbit of requested components. Preserve the existing D tracer, completion, fold, provenance, schedule and vector interface. Build a compression adapter and its proofs; do not introduce another tracer or operational mirror cache.
>
> 1. Recognise mirror relationships from recorded finite data.
>
> Use `scheduleD` and the closed paths already carried by its requests. Prove the schedule-level facts needed about each request’s entry, path membership, component coverage and distinctness.
> Use the existing entry-preserving reflection:
> `reflectEntry p = cross (reflectHalfEdge p)`.
> A natural finite recognition test is whether `reflectEntry req.entry` belongs to another request’s saved closed path. Establish its exact correspondence with reflected-component membership under the appropriate actual-return, correct-geometry and reflection hypotheses.
> Keep raw reflection, entry-preserving reflection and reflected local arcs distinct. Do not assume directed paths are reflected in the same order.
> Recognition and representative selection must use finite operational data only. Actual history, semantic component membership and symmetry proofs belong in correctness theorems, not definitions. No new geometry, visitedness or parity oracle is permitted for this finite recognition step.
>
> 2. Construct a deterministic finite partition and indexing.
>
> Define stable representatives, preferably by first schedule position, and a map from every original request position to a compressed coordinate.
> Prove that, on an actual D-aware schedule under the stated hypotheses, two positions share a compressed coordinate exactly when their components are equal or mirror images. Derive this classification from the recognition theorem; do not accept a correct partition as an unexplained input.
> Prove index bounds, representative membership, representative consistency, complete coverage and use of every compressed coordinate. Handle the empty schedule explicitly.
> Do not assume the supplied contexts or schedule contain every reflected partner. A represented orbit with only one requested member remains a singleton.
> Prove the compressed dimension is at most the original schedule length. If proving classes have at most two members, derive it from reflection involutivity and request-component uniqueness. Do not infer universal halving or require a classification of self-mirror curves.
>
> 3. Prove compression and expansion precisely.
>
> Define compression of a full D vector by reading representative coordinates, and expansion of a compressed vector by assigning each original request its orbit coordinate.
> Prove the appropriate round trips:
>
> * compression after expansion recovers every compressed vector, under the proved indexing conditions;
> * expansion after compression recovers a full vector when it is constant on the recognised classes.
>
> Do not claim the second identity for arbitrary full vectors.
> Use the existing mirrored-history theorems to prove every actual-history-correct D vector satisfies the required compatibility. Conversely, prove that correctness at the selected representatives suffices for the expanded vector’s `VecCorrect` premise.
> State the compressed correctness predicate in terms of actual history at representatives. Do not encode the desired decisions as its definition.
>
> 4. Integrate with the existing D fold and provenance.
>
> Feed expanded vectors into the unchanged D vector interface. Prove that a compatible full vector and its compressed representation produce exactly the same completed execution: receipts, D witnesses, paths, supplied labels, cache and transcript.
> Lift actual-history decision correctness, conditional completeness under adequate budgets, and explicit exhaustion. Preserve D’s zero-label theorem independently of compressed-vector correctness.
> Relate each external-input provenance root to its compressed coordinate and representative. Paired requests may use the same coordinate.
> Keep the distinction between the number of supplied coordinates and the number of request events explicit. The unchanged fold may still emit two request events carrying the same compressed coordinate. Do not claim fewer requests, queries, trace steps or measured work.
>
> 5. Account for preparation and footprint determinism.
>
> The partition itself should require no oracle reads beyond the saved request data. Prove its determinism from that data.
> `scheduleD` already depends on permitted geometry and visitedness answers. When comparing constructions under different oracle functions, account explicitly for the footprint used to construct the schedule. Derive equality of schedules and layouts before identifying dependent vector indices.
> You may state preparation and completed-fold footprints separately and combine them. Do not infer layout stability merely from agreement on the later fold’s footprint, or describe schedule construction as a free preliminary pass.
> For a supplied fixed layout, prove the resulting interface’s finite-footprint determinism using the existing D fold theorems. State any casts or transports between finite index types explicitly.
> Keep arbitrary-oracle operational results separate from actual-history soundness.
>
> 6. Preserve the exact mathematical boundary.
>
> List assumptions by theorem. Reuse `RealisesArcs`, `BlockAligned`, correct restricted oracles, initial reflection invariance, valid supplied contexts and odd-return hypotheses exactly where needed. Derive stage reflection from the existing preservation theorem.
> Budgets and contexts remain externally supplied. Correctness of external coordinates remains conditional. This milestone supplies no necessity or minimality result on the blank trajectory.
> Defer operational mirror caching, automatic context and budget production, executable extraction, the complete M6/M7 transducer and further residual elimination. Do not introduce empirical or asymptotic claims.
>
> 7. Verify, preserve and report.
>
> Preserve every completed definition and theorem statement. Prefer reusable finite-list helpers and small new adapter modules over duplicating the existing fold.
> Before any verification write, add `docs/anchor_d_completion_evidence` to the protected archives. Preserve all nineteen existing parity evidence archives byte for byte. Use a fresh, previously absent evidence destination.
> Rehearse refusal checks only in scratch replicas, including protected archives, descendants, aliases, existing destinations and paths outside the permitted evidence area. Run the required builds, statement probes, kernel-axiom audit and preservation checks. Run verification that regenerates historical root outputs in a scratch copy and compare them byte for byte.
> Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata, caches and generated files. Preserve all frozen M6 documents, plan, tool, run outputs, transcript and hash lists.
> Do not run validation, simulations, replay, witness generation, benchmarks, binary-dump inspection, statistic recomputation, trajectory extensions or token creation. Do not start Addendum 4.
> Write a correspondence report giving the recognition test, partition and indexing definitions, exact round-trip conditions, footprint accounting, actual-history assumptions, verification evidence and remaining gaps.
> Commit only explicit authorised paths. Do not amend earlier commits or push. If a substantive obstruction appears, preserve a compiling partial result and report the obstruction without silently strengthening the assumptions.
