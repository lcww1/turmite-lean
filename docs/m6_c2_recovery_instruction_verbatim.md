# Commission — bounded milestone: sound singleton selection, observable stopping search, and the precise conditional fuelled-recovery theorem (recorded verbatim)

Received 2026-11-09 (the orchestrating session's clock: the commission arrived after its 21:52:12 GMT clock entry that preceded its relay of the previous milestone and before its 22:09:38 GMT save — no arrival timestamp exists; the orchestrating session wrote the commission file and its clock read 22:09:38 GMT immediately after the save; in the same command its preflight read HEAD `63e34609391e129c77eb4771a738d34eb7be4691` on `lean/m6-c2-labels-2026-11-09`, repository root `/Users/liamwelsh/Claude/turmite-lean`, with no modified or staged tracked file, 17 untracked entries in normal mode (all `??`: `backups/` and sixteen `docs/postrelease_*` entries), 1,514 entries with `--untracked-files=all`, 4,660 tracked files, 61 local branches before the new one, four tags and no upstream; it touched its protected-tree marker at 22:09:39 GMT and hashed the baseline — the 56 evidence archives (the verifier's 55 `historical` entries plus `docs/m6_c2_labels_evidence`), 459 files, with no untracked entry inside them, and the 4,660 tracked files; it did not run `lean --version` this time); recorded 2026-11-09 22:26:31 GMT, before any other work of the milestone, with branch `lean/m6-c2-recovery-2026-11-09` checked out at commit 63e34609391e129c77eb4771a738d34eb7be4691. The milestone's agent confirmed that commit as HEAD on branch `lean/m6-c2-recovery-2026-11-09`, with repository root `/Users/liamwelsh/Claude/turmite-lean` (`git -C /Users/liamwelsh/Claude/turmite-lean rev-parse --show-toplevel`), at 2026-11-09 22:24:56 GMT (the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; `lean --version`, run inside the repository, printed `Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`); before that preflight, in a command that printed no clock time, it had read the commission file in full and confirmed its 87 lines and sha256; at 22:25:07 GMT it checked that none of `docs/m6_c2_recovery_instruction_verbatim.md`, `docs/m6_c2_recovery_report.md` and `docs/m6_c2_recovery_evidence` existed, confirmed the previous report's 33,875 bytes and sha256 (4ce8b5a5558201d1b048865c52a67468dc84cfecf2ca2a11ed5d08c8b1efb3ee), and counted 1,514 entries with `--untracked-files=all`, 4,660 tracked files and no staged or modified tracked file; and at 22:25:30 GMT it counted 62 local branches and four tags and confirmed an empty `git diff --stat HEAD` and an empty index, that `lean/m6-c2-labels-2026-11-09` resolves to the same commit, that the new branch has no upstream and that no porcelain line other than `??` exists. The commission's dedicated branch was created by the orchestrating session, not by the milestone's agent: it created `lean/m6-c2-recovery-2026-11-09` from that commit (the HEAD of `lean/m6-c2-labels-2026-11-09`) at 2026-11-09 22:10:30 GMT with `git -C /Users/liamwelsh/Claude/turmite-lean switch -c lean/m6-c2-recovery-2026-11-09`, after checking the toplevel, HEAD, the absence of modified tracked files and the absence of the branch, alone in its own command (62 local branches after it), because the permission classifier refuses agents' branch commands; the milestone's agent ran no branch command. This agent never read, listed, wrote or ran anything in either protected tree (`/Users/liamwelsh/Claude/vant-hunts`, `/Users/liamwelsh/Claude/Turmites`). The record was written in the milestone's scratch directory at 22:26:31 GMT and placed in the repository with one `cp`. The commission text below is appended by `cat` from the file supplied by the orchestrating session (87 lines, sha256 e2e06dfaf951bf0f31db0eda9e7e6cea63d01dcea925bd24f8eb2e7aedc324ff), not retyped.

---

Begin a bounded Lean milestone: sound singleton selection, observable stopping search, and the precise conditional fuelled-recovery theorem.
Work in `/Users/liamwelsh/Claude/turmite-lean` from reviewed baseline `63e34609391e129c77eb4771a738d34eb7be4691`.
Confirm HEAD, repository root and the unfiltered working tree. Preserve the author’s untracked material. Create a dedicated branch and record this commission verbatim with the clock time before substantive work. Target Git operations explicitly at the absolute repository path.
Preserve frozen M6 files, existing definitions and theorem statements, and every evidence archive. Keep `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` untouched. Use the pinned toolchain from the correct working directory; do not alter toolchains or repair unrelated checkouts.
Continue M1 and M2 within their recorded scope. U1 remains unresolved. Everything here is symbolic: no concrete trajectory or candidate evaluation, synthetic witness, Golly run, extraction, empirical validation, push, amendment of earlier commits or Addendum 4 work is authorised.
These are targets to prove. Report an obstruction rather than weakening them silently.

1. Correct the soundness/completeness distinction.

Append a labelled correction to `docs/m6_c2_labels_report.md`, preserving its previous bytes.
Withdraw the statement that selecting a value is “correct only under (a).” The reviewed `c2LabelSurvey_singleton_own` already proves that a completed singleton supplies the authentic odd input’s actual label without `DeterminedByData`. A selector that returns a value only for a singleton is therefore sound without that global hypothesis. Determination is needed for guaranteed recovery at every authentic odd input.
Separate the remaining obligations: the concrete selector, an operational stopping mechanism, the mathematical M1/M2 recovery contract, elementary-step accounting, and executable record representation. Do not treat these as interchangeable or claim that resolving U1 is necessary merely to prove a theorem in the existing mathematical access model.
Do not alter archived evidence.

2. Define the singleton selector.

Define a pure selector on captured `C2LabelReadout`:

* incomplete → `none`;
* complete with exactly `[v]` → `some v`;
* complete with any other label list → `none`.

It must never choose a value from `[0, 1]`, treat an incomplete result as an empty completed set, or supply a default label.
Provide the public composition using the reviewed `c2LabelSurvey` once. Retain its captured readout and accounting; expose the `Option Parity` answer as a projection.
Operational inputs are only R, the original restricted rotor and visitedness oracles, e and public fuel. No authenticity proof, determination hypothesis, return index, history, certificate, adequate budget or supplied answer may enter the definition.
Prove:

* the exact branch equations;
* no additional oracle question or stored-record read;
* footprint determinism from the captured readout’s transcript;
* soundness at every fuel for authentic odd inputs whenever the answer is `some v`, without `DeterminedByData`;
* persistence of a returned value at every larger fuel, deriving readiness and using reviewed stability;
* under `DeterminedByData`, eventual return of the authentic input’s actual label.

Do not interpret `none` as an authenticity rejection. It includes incompleteness, completed-empty and completed-two-label results.

3. Implement an explicit bounded stopping search.

Implement a separate search that examines trial fuels `0, 1, …, limit` in order and stops at the first completed `c2LabelSurvey` result. Specify the inclusive endpoint convention explicitly.
Use ordinary finite recursion and the readout’s Boolean completion test. Do not implement the stopping fuel through `Classical.choose`, `Nat.find` on a semantic existence theorem, a supplied threshold, or a compatibility/history predicate.
Stop on completion of the label set, regardless of whether it is empty, singleton or two-label. Ambiguity is a completed result, not a reason to search indefinitely.
Retain every attempted trial fuel and its actual captured readout, including the stopping attempt. Distinguish search exhaustion from completion. On completion, return the discovered trial fuel and the captured completed result. Do not evaluate or account for trials after the stop.
Prove positional provenance, the zero-limit case, at most `limit + 1` attempts, and:

* every recorded attempt is the reviewed readout at its recorded trial fuel;
* completion occurs at the least completed trial within the searched range;
* exhaustion means no trial in that range completed;
* if a completed trial exists within the range, the search completes;
* increasing the limit after completion preserves the stopping fuel, captured result and entire executed attempt list.

All stopping information must be derived from actual captured results.

4. Account for the whole search execution.

The search repeats the reviewed observer across attempts. Its external transcript must therefore concatenate the actual attempted readouts’ transcripts chronologically, including unsuccessful attempts and the stopping attempt.
Do not substitute the final attempt’s transcript for the whole search footprint. Do not deduplicate repeated questions or claim the single-observation query bound for the entire search.
Likewise concatenate the actual comparison-read accounts, tagged by trial fuel while preserving candidate and local read positions. Keep this distinct from the inherited observer access accounting.
Prove lawfulness, recorded-answer correctness and finite bounds by summing the attempted executions’ reviewed accounts. The attempt-count bound is not an elementary-operation bound.
Derive search footprint determinism from agreement on the first search execution’s entire recorded external transcript: equal attempted readouts, equal stopping decisions, equal stopping fuel, equal result and equal accounting. Do not assume intermediate execution equality.

5. Prove data-driven stopping and exactness.

At authentic inputs with correct original-domain oracles, use `c2LabelSurvey_eventually` to prove that the bounded search eventually succeeds as its public limit increases.
The successful result must contain a stopping fuel obtained by the search itself. Prove that the captured label set is exactly the unchanged `blankLabelSet`, and that every larger trial fuel gives the same reviewed readout.
Existential witnesses may occur inside the termination proof. They must not become operational inputs or be used to manufacture the returned stopping fuel.
For authentic odd inputs, prove the completed result is nonempty. Without a determination hypothesis it may be singleton or two-label.
Under `DeterminedByData`, prove that the search eventually stops with the singleton containing the actual label. Applying the selector to that captured result must be sound and stable.
State precisely what has been obtained: an observable stopping procedure in the M1/M2 mathematical model. Do not equate trial fuel, search limit, number of attempts and elementary execution time.

6. Prove the precise conditional recovery equivalence.

For the concrete selector of item 2, state explicitly the property:
For every authentic odd blank-return situation, there exists N such that every fuel at least N returns `some` of that situation’s actual crossing label.
Prove that `DeterminedByData` is equivalent to this concrete eventual-recovery property.
The forward direction uses the reviewed eventual-singleton theorem. For the converse, compare two authentic odd situations sharing R and e with pointwise-equal restricted oracle functions, choose a common sufficiently large fuel, and derive equality of their actual labels. Do not assume equal return indices.
Relate this result to the unchanged `DeterminedByFiniteObservations` through the reviewed `determination_equiv`.
Keep the claims precise: this proves an equivalence of properties for the explicitly constructed mathematical rule; it proves none of those determination properties true. Do not silently identify it with a stronger executable or elementary-step interpretation of achievement (c).
In the report, map the results to the existing wording of (c), naming any remaining interpretation or implementation obligation. Preserve the established M1/M2 access contract rather than introducing a new one.

7. Verify, report and stop.

Use additive modules and necessary integration edits, plus the authorised append-only report correction.
Before verifier writes, protect all 56 existing archives, including `docs/m6_c2_labels_evidence`. Confirm the baseline of 5,919 signatures, 10,442 kernel records and 459 protected archive files.
Run the established scratch refusal rehearsal, fresh-destination verifier, signature and kernel-record inclusion checks, archive preservation checks and scratch root-verifier comparison. Record every attempt accurately.
Audit especially: singleton-only selection, unconditional partial soundness versus determination-dependent completeness, inclusive search bounds, first-completion stopping, absence of hidden thresholds, actual multi-attempt transcripts, persistence, and both directions of the concrete recovery equivalence.
Write a concise report distinguishing proved recovery properties, the remaining truth of determination on R, mathematical access assumptions, representation and cost-model limitations. Commit only authorised paths, without pushing or amending earlier commits.
Stop before executing the search, asserting universal determination or non-determination on R, resolving U1, integrating the selector into M6/M7, eliminating residual inputs, empirical execution and Addendum 4.
