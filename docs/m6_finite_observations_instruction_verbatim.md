# Commission — bounded milestone: finite lawful observations determine the complete permitted oracle data on R, and full-data determination is equivalent to finite-observation determination on R (recorded verbatim)

Received 2026-11-07 (the orchestrating session's clock: about 15:27 GMT; its first preflight command ran at 15:27:12 GMT and read HEAD `f0631e9bc5ae24be7ea54545e84ca3e24e5d86f5` on `lean/m6-lawful-exploration-2026-11-07` with 17 porcelain lines, all untracked, and it saved the commission file at 15:36:44 GMT); recorded 2026-11-07 15:47:46 GMT, before any other work of the milestone, with branch `lean/m6-finite-observations-2026-11-07` checked out at commit f0631e9bc5ae24be7ea54545e84ca3e24e5d86f5. The milestone's agent confirmed that commit as HEAD on branch `lean/m6-finite-observations-2026-11-07` at 2026-11-07 15:46:39 GMT (the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; none of `docs/m6_finite_observations_instruction_verbatim.md`, `docs/m6_finite_observations_report.md` and `docs/m6_finite_observations_evidence` existed, checked at 15:46:46 GMT). The commission's dedicated branch was created by the orchestrating session, not by the milestone's agent: it created `lean/m6-finite-observations-2026-11-07` from that commit (the HEAD of `lean/m6-lawful-exploration-2026-11-07`) at 2026-11-07 15:37:06 GMT with `git -C /Users/liamwelsh/Claude/turmite-lean switch -c …`, after checking `rev-parse --show-toplevel` and HEAD in the same command, because the permission classifier refuses agents' branch commands; the milestone's agent ran no branch command. This agent never read, listed, wrote or ran anything in either protected tree (`/Users/liamwelsh/Claude/vant-hunts`, `/Users/liamwelsh/Claude/Turmites`). The record was written in the milestone's scratch directory at 15:47:46 GMT and placed in the repository with one `cp`. The commission text below is appended by `cat` from the file supplied by the orchestrating session (90 lines, sha256 4df2ffc6442c2cdd870dc8e16791be5b09b8c95b36c81684121b6fb282b8f426), not retyped.

---

Begin a bounded Lean milestone: finite lawful observations determine the complete permitted oracle data on R, and consequently full-data determination is equivalent to finite-observation determination on R.
Work in `/Users/liamwelsh/Claude/turmite-lean` from reviewed baseline `f0631e9bc5ae24be7ea54545e84ca3e24e5d86f5`. Confirm HEAD and the unfiltered working tree, preserve the author’s untracked material, create a dedicated branch, and record this commission verbatim with the clock time before substantive work.
Use explicit absolute repository targeting for Git mutations and verify the repository root before them; do not rely solely on an inherited working directory or a leading directory change. Keep both protected reference trees untouched. No branch repair in either reference tree is part of this commission.
Preserve frozen M6 files, existing definitions and theorem statements, and all evidence archives. No empirical execution, exploration run, trajectory evaluation, synthetic witness, extraction, validation rerun or Addendum 4 work is authorised.
The mathematical target below is a proposal to prove, not an authorised conclusion. Report any obstruction rather than weakening it silently.

1. Extend the completed exploration with finite rotor observations.

Define an observer whose operational inputs are only:

* The stored record R.
* Its existing restricted rotor oracle o.
* Its existing restricted visitedness oracle ov.
* A public fuel used to totalise the reviewed exploration.

Run the unchanged exploration first.
On exhaustion, retain its captured state and visitedness transcript and make no rotor questions.
On completion, use its actual positive list E. In a fixed order, ask the rotor oracle once at each cell of E outside `R.Material`. Cells inside the material need no external rotor question.
No start field, return index, semantic presentation, bounding box, certificate, correctness proof, parity answer or history-dependent budget may enter this observer. The finite rotor sampling needs no separately supplied adequate budget.
Blankness is used only in the correctness proofs below. Do not replace any actual oracle answer by a blank inference in the observer.

2. Use the reviewed query language and prove accounting.

Bridge the new `VisQuestion` records to the existing `Query.vis` constructor, preserving order, answers, lawfulness and agreement. Reuse the existing `Query` type without changing it.
The combined transcript must be the captured exploration transcript followed, only on completion, by the rotor questions actually made on E.
Prove, for arbitrary records and oracle functions:

* Explicit completion and exhaustion branches.
* Every visitedness question lies outside the original N-domain.
* Every rotor question lies outside the original material.
* All recorded answers are the answers actually used.
* No cell is asked twice within either question type.
* At most |E| additional rotor questions.
* Stability of the completed output and transcript under larger exploration fuel.
* Footprint determinism from agreement on the first execution’s combined transcript alone.

Derive equal exploration outputs before comparing the generated rotor-sampling domains. Do not assume those domains equal.
At an authentic return with m distinct visited cells, derive the total external-event bound `1 + 5m` from the reviewed exploration bound and the rotor-sampling bound. Keep stored reads separate from external questions.

3. Prove that the finite observations determine both full oracle functions.

Consider two authentic blank returns, possibly at different indices, realising the same R, with their own correct restricted oracle pairs.
Suppose the first observer completes and the second pair agrees with its combined transcript.
Derive, in order:

* The second exploration produces the same completed E, through footprint determinism.
* Both actual visited sets are exactly E, through the reviewed frontier/completeness results.
* The two restricted visitedness oracle functions are equal on their entire common domain.
* The rotor answers agree at every cell of E outside the material.
* Outside E, both actual symbol fields are blank, using `unvisited_symbols_start` and the equality of their visited sets with E.
* Therefore the two restricted rotor oracle functions are equal on their entire common domain.

Do not assume equality of global oracle functions, full symbol fields, return indices or crossing labels.
The two oracle domains are those of the same R; make their dependent typing explicit.
Restrict the full-oracle conclusion to the blank trajectory. The visited-set frontier theorem allows different starts, but that does not justify the blankness argument for arbitrary different starts.
Prove the converse as well: equality of both full oracle functions implies agreement with the recorded transcript. Thus, among authentic blank returns sharing R, this finite transcript characterises equality of the permitted oracle data.

4. Keep completion and authenticity separate.

Prove existence of sufficient exploration fuel from `exploration_terminates`, and stability of the joint observer thereafter.
The sufficient witness may occur in the theorem proof, never as hidden information consumed by the observer. Any two fuel values at which it completes must give the same completed observations, by stability through their maximum.
Handle the zero return. No oddness is needed for the full-oracle theorem if the proof does not use it.
For inauthentic inputs, claim only the proved execution, accounting and determinism properties. Completion is not an authenticity test.

5. Formalise the implication between achievements (a) and (b).

Read the exact quantifiers in §4.1–§4.3 of the current-data determination report.
Introduce clearly documented propositions for the blank trajectory:
(a) At arbitrary odd blank returns, equality of the entire permitted data and the representative half-edge implies equality of the actual crossing-parity label.
(b) At every authentic odd blank-return situation, a finite lawful transcript carrying that situation’s answers suffices to force the same label at every other authentic odd blank return with the same stored record and representative half-edge that agrees on the transcript.
Keep the comparison indices independent. Do not replace agreement on a finite transcript by equality of whole functions in (b).
Prove (a) ⇒ (b) using a completed observer transcript and the full-oracle theorem of item 3. Prove (b) ⇒ (a), and state the equivalence.
This proves an equivalence of properties. It does not prove either property holds, does not establish that Λ is always a singleton, and does not compute a parity label.
Whole-record equality is a hypothesis of the comparison of situations, exactly as in (a) and (b). The observer must not decide equality of records.
No blank-walk replay, M2 interpretation, candidate enumeration, C2 comparison or achievement (c) is needed or authorised here. State precisely which pointwise classical domain decisions remain in the mathematical operational model.

6. Verify, report and stop.

Use additive modules and only necessary integration edits. Before any verifier write, protect all 48 existing archives, including the lawful-exploration archive. The baseline is 4,963 signatures, 8,878 kernel records and 329 archive files.
Run the established scratch refusal rehearsal, verifier into a fresh destination, signature/kernel-record inclusion checks, archive preservation checks and scratch root-verifier comparison. Report every attempt accurately.
Check the operational binders, failure branches, actual combined transcript, original query domains, full-oracle conclusion and the quantifiers of both determination properties. Use a negative control capable of detecting an illicit global-oracle-equality premise in the finite-observation result.
Write a concise correspondence report distinguishing:

* Arbitrary-input execution properties.
* Authentic-return completeness of the finite observations.
* The conditional equivalence (a)_R ⇔ (b)_R.
* The still-open truth of those properties and construction of a parity-recovery rule.

Commit only authorised paths, without pushing or amending earlier commits.
Stop before C2, candidate replay or enumeration, the complete procedure P, executable representation work, empirical execution, residual-elimination claims and Addendum 4.
