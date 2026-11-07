# Commission — bounded milestone: lawful visited-set exploration, finite-frontier completeness and the resulting input to L9 (recorded verbatim)

Received 2026-11-07 (the orchestrating session's clock: about 10:32 GMT; its preflight read HEAD `b30cbd785f28f735dbc952dee1d6552f62a7829f` with 17 porcelain lines at 10:32:22 GMT, and it saved the commission file at 10:33:12 GMT); recorded 2026-11-07 10:56:50 GMT, before any other work of the milestone, with branch `lean/m6-lawful-exploration-2026-11-07` checked out at commit b30cbd785f28f735dbc952dee1d6552f62a7829f. The milestone's agent confirmed that commit as HEAD on branch `lean/m6-lawful-exploration-2026-11-07` at 2026-11-07 10:55:45 GMT (the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; none of `docs/m6_lawful_exploration_instruction_verbatim.md`, `docs/m6_lawful_exploration_report.md` and `docs/m6_lawful_exploration_evidence` existed, checked at 10:55:58 GMT). The commission's dedicated branch was created by the orchestrating session, not by the milestone's agent: after its own preflight (HEAD `b30cbd785f28f735dbc952dee1d6552f62a7829f`, 17 porcelain lines) it created `lean/m6-lawful-exploration-2026-11-07` from that commit (the HEAD of `lean/m6-finite-projection-2026-11-07`) at 2026-11-07 10:39:18 GMT, because the permission classifier refuses agents' branch commands; the milestone's agent ran no branch command. Before this agent ran, at 2026-11-07 10:34:45 GMT, the orchestrating session's first branch command was executed by the shell harness in the protected checkout `/Users/liamwelsh/Claude/Turmites` instead of this repository (a parallel batch of shell calls lost its leading directory change); it created a branch `lean/m6-lawful-exploration-2026-11-07` at that repository's HEAD `6ad665468715c47fcc693e4e8adc3d963a3b100f` and moved its HEAD to it. No working-tree file, index entry or object of that repository changed. The orchestrator's two attempts to restore `main` and delete the stray branch were refused by the permission classifier, so that checkout is left on the stray branch for the author to restore. This agent never read, listed, wrote or ran anything in either protected tree. The record was written in the milestone's scratch directory at 10:56:50 GMT and placed in the repository with one `cp`. The commission text below is appended by `cat` from the file supplied by the orchestrating session (78 lines, sha256 aa6e308958bd73ad090c4226e93abc9619bcc9148e7371c526ca03387829abc8), not retyped.

---

Begin a bounded Lean milestone: lawful visited-set exploration, finite-frontier completeness and the resulting input to L9.
Work in `/Users/liamwelsh/Claude/turmite-lean` from reviewed baseline `b30cbd785f28f735dbc952dee1d6552f62a7829f`. Confirm HEAD and the unfiltered working tree, preserve the author’s untracked material, create a dedicated branch, and record this commission verbatim with the clock time before substantive work.
Preserve frozen M6 files, existing definitions and theorem statements, and every evidence archive. Keep `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` untouched.
This commission authorises mathematical definitions and Lean proofs. Do not execute an exploration, evaluate a trajectory, inspect empirical witnesses, rerun validation, extract an executable, implement the complete parity search or begin Addendum 4.

1. Fix the operational interface and timestamp.

The explorer receives only the stored record R, its restricted visitedness oracle ov and a public fuel parameter used solely to totalise the traversal.
It must not receive a start field, return index, actual visited set, exhaustive presentation, bounding box, history-dependent budget, certificate, parity answer or correctness proof.
Every visitedness value must be exactly the existing `visitedLookup R.erase ov` at T_i:

* Inside `R.erase.NDom`, read the stored N.
* Outside it, ask ov on its existing subtype domain.

Do not use `visited2Q`, its forced-visited branch, or any T_{i+2} adapter: those have the wrong timestamp for this task.
Use the existing classical pointwise domain decision. State explicitly that this remains a mathematical operational model; it does not resolve U1’s executable record representation. No blank-walk replay or M2 interpretation is needed.

2. Define a deterministic, fuelled exploration.

Use a FIFO exploration from the origin, with neighbours considered in a fixed documented order, such as north, east, south, west.
Mark cells as discovered when enqueued so that each cell is processed at most once. Expand neighbours only after a true visitedness answer.
Retain:

* The pending queue and discovered cells.
* The processed cells with their captured Boolean answers.
* The positive cells E and negative frontier F.
* The chronological external-query transcript.

Distinguish completion, detected by an empty queue, from fuel exhaustion with pending work. An exhausted prefix must not claim that its positive set is the complete visited set.
Handle empty-queue and zero-fuel branches explicitly. Charge one fuel unit per processed cell. No semantic search or classical choice of a finished answer may replace this traversal.

3. Prove the execution invariants and query accounting.

Prove duplicate-freedom, queue/processed disjointness, the partition of processed cells by their captured answers, and provenance of every discovered cell.
Every external event must be a visitedness question outside the original N-domain, carrying the answer actually used. Stored reads emit no external question. There are no rotor questions or parity inputs.
The transcript must come from the execution actually produced, including exhausted prefixes. Do not reconstruct it by rerunning an exploration.
Account separately for all pointwise visitedness lookups and the external questions among them. Prove each cell is looked up at most once.
Prove stability: once an execution completes, larger fuel produces the same completed cell data and transcript.

4. Prove termination and actual-history correctness.

Use the reviewed visited-set foundations in `VisitedSet.lean`.
At an authentic positive return, prove:

* Every positive answer describes a genuinely visited cell.
* The exploration eventually completes.
* On completion, E is exactly the full visited set.
* Every neighbour of E has been processed; its answer places it in E or F.

Completeness must use the actual walk’s connectivity, through `visited_closure` or `visitedLookup_closure_of`. A finite negative frontier alone is insufficient.
Derive the bound of at most `1 + 4m` processed cells, where m is the number of distinct genuinely visited cells. Prove the corresponding sufficient-fuel bound with the precise empty-queue convention. The finite semantic presentation used in this proof is not an operational input.
Handle the zero return separately. State the strongest general actual-return theorem supported by the proof, then give the blank odd-return specialisation. Do not introduce oddness, reflection, rotor correctness or parity correctness where unnecessary.
For arbitrary inauthentic inputs, retain the execution invariants and fuelled behaviour. Do not claim global visited-set completeness or authenticity detection.

5. Prove footprint determinism and finite-frontier completeness.

For the same R and fuel, agreement of a second visitedness oracle on the first execution’s recorded external questions must imply the same output and transcript. Require no agreement elsewhere.
Then prove the substantive frontier theorem:
If the first execution completes at an authentic return, every other authentic return realising the same R whose visitedness oracle agrees on that finite transcript has exactly the same visited set E.
The other return may have a different index. Derive its completeness from authenticity and connectivity; do not assume equal global oracle functions or supply its visited set.
Keep this theorem distinct from equality of two executions.

6. Connect the completed exploration to L9.

For a completed authentic blank-return execution, derive
`∀ x, visitedLookup R.erase ov x = true ↔ x ∈ E`
and use its actual duplicate-free output E to instantiate the unchanged `blankLabelSet_iff_bounded`.
The bound must be computed from the returned list length. The explorer must not inspect the unknown actual index or a semantic visited-set list.
State the limitation precisely: this supplies L9’s visited-set presentation from lawful observations. Its candidate-compatibility conditions remain semantic. It does not implement candidate enumeration, finite record comparison, Theorem F or parity recovery.

7. Verify, report and stop.

Use additive modules and only necessary integration edits to imports, generated statements and verifier registration/protection.
Before any verifier write, protect all 47 existing archives, including `docs/m6_finite_projection_evidence`. The baseline is 4,824 signatures, 8,678 kernel records and 318 archive files.
Run the established scratch refusal rehearsal, the verifier into a fresh destination, signature/kernel-record inclusion checks, and the scratch root-verifier comparison. Preserve existing archive bytes and report every verification attempt accurately.
Provide correspondence checks for the operational binders, T_i lookup, completion/exhaustion distinction, query domains, stability, termination, frontier theorem and L9 corollary. Do not substitute textual checks for reading the theorem statements and proofs.
Write a concise report separating arbitrary-input execution properties, actual-history correctness and remaining implementation obligations. Commit only authorised paths, without pushing or amending earlier commits.
Stop before candidate enumeration, finite record comparison, spatial-carrier lemmas, the complete recovery procedure, empirical execution, determination or non-determination claims on R, and Addendum 4.
