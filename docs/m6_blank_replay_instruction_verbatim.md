# Commission — bounded milestone: finite-state blank replay and bounded candidate generation, with exact correspondence to the genuine walker (recorded verbatim)

Received 2026-11-08 (the orchestrating session's clock: about 09:45 GMT; its first preflight command ran at 09:45:45 GMT and read HEAD `73cb3f8d2edea50dbdec1970ba5b85a781448a59` on `lean/m6-c2-criterion-2026-11-07`, repository root `/Users/liamwelsh/Claude/turmite-lean`, with 17 porcelain lines, all untracked (1,514 entries with `--untracked-files=all`), and 4,518 tracked files; it saved the commission file at 09:46:49 GMT and hashed the 50-archive baseline, 358 files, at 09:48:09 GMT); recorded 2026-11-08 10:15:16 GMT, before any other work of the milestone, with branch `lean/m6-blank-replay-2026-11-08` checked out at commit 73cb3f8d2edea50dbdec1970ba5b85a781448a59. The milestone's agent confirmed that commit as HEAD on branch `lean/m6-blank-replay-2026-11-08`, with repository root `/Users/liamwelsh/Claude/turmite-lean` (`git -C /Users/liamwelsh/Claude/turmite-lean rev-parse --show-toplevel`), at 2026-11-08 10:14:21 GMT (the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; 1,514 entries with `--untracked-files=all`; 4,518 tracked files; none of `docs/m6_blank_replay_instruction_verbatim.md`, `docs/m6_blank_replay_report.md` and `docs/m6_blank_replay_evidence` existed, checked by the agent's next command in the same minute). The commission's dedicated branch was created by the orchestrating session, not by the milestone's agent: it created `lean/m6-blank-replay-2026-11-08` from that commit (the HEAD of `lean/m6-c2-criterion-2026-11-07`) at 2026-11-08 09:48:29 GMT with `git -C /Users/liamwelsh/Claude/turmite-lean switch -c …`, after checking `rev-parse --show-toplevel` and HEAD in the same command, because the permission classifier refuses agents' branch commands; the milestone's agent ran no branch command. This agent never read, listed, wrote or ran anything in either protected tree (`/Users/liamwelsh/Claude/vant-hunts`, `/Users/liamwelsh/Claude/Turmites`). The record was written in the milestone's scratch directory at 10:15:16 GMT and placed in the repository with one `cp`. The commission text below is appended by `cat` from the file supplied by the orchestrating session (88 lines, sha256 cd5cf56de19c00046c45e36ec8c1a0c2a7a9535370079d5171b7b2f0e2407565), not retyped.

---

Begin a bounded Lean milestone: finite-state blank replay and bounded candidate generation, with exact correspondence to the genuine walker.
Work in `/Users/liamwelsh/Claude/turmite-lean` from reviewed baseline `73cb3f8d2edea50dbdec1970ba5b85a781448a59`.
Confirm HEAD, repository root and the unfiltered working tree. Preserve the author’s untracked material. Create a dedicated branch and record this commission verbatim with the clock time before substantive work. Use explicit absolute repository targeting for Git mutations.
Preserve frozen M6 files, existing definitions and theorem statements, and all evidence archives. Keep both protected reference trees untouched.
For this commission, explicitly adopt the audit’s M2 reading for this new R-specific construction: the blank start and public step rule may be constants of an internally constructed replay. No supplied history, return index, certificate, crossing label or history-dependent budget is permitted. This does not change the frozen M6 interface or assert a class-independent recovery rule.
Define and prove the construction symbolically. Do not evaluate a trajectory, enumerate concrete candidates, run examples, invoke Golly, rerun validation, extract an executable or begin Addendum 4.
The targets below are proposals to prove, not authorised conclusions. Report an obstruction rather than weakening them silently.

1. Define a genuinely finite replay state.

Use a finite cell list D, removing duplicates internally. Let m be its resulting length.
Represent only the data needed by the reviewed finite projection:

* Symbols on D.
* Head position and heading.
* Visitedness on D.
* Crossing-counter parities for physical edges incident to D.

Use finite tables, lists or finite-indexed data. Do not retain arbitrary symbol-field, visitedness or counter functions in the operational state.
Handle both half-edge representatives of a physical edge exactly. If both endpoints lie in D, an update must not double-toggle the same physical crossing. Prove the appropriate consistency invariant and a well-defined parity decoder for either representative.
The initial state is blank, at the origin heading north, with no visited cells and zero counters. The initial axis edge is not a crossing.
The operational definitions must not use `returnTime`, `lapIter`, `historyParity`, certificates, `Classical.choose`, or classical decisions of semantic curve predicates. Those may occur in correctness proofs where needed. Use the existing public turning and symbol-update rules.

2. Prove exact step correspondence and stopping behaviour.

Define the finite step only while the head lies in D. Prove correspondence to the genuine `step`, including symbols, heading, visitedness and incident-edge parities.
Respect the visitedness convention: the departure cell becomes visited; merely arriving at a new cell does not mark it visited.
Stop as soon as the head lies outside D, before taking another step or looking up a symbol there. Retain the terminal state and time with an explicit exit reason.
Also support a finite time cap. State precisely which times are inspected and prove the boundary equations. The cap B must include candidate inspection at time B when that state is inside D; avoid an off-by-one loss.
Derive the correspondence to `W blank t` by induction. Use the reviewed before-departure lemmas to justify reconstruction of the full symbol field and visited set by blank/false defaults outside D, and zero counters on edges with neither endpoint in D.
No authenticity hypothesis belongs in the replay’s operational inputs.

3. Generate raw candidate snapshots without a return index.

At each inspected state, select a candidate exactly when:

* The head is at the origin heading north.
* The axis-edge counter parity is one.
* Every cell of D has been visited.

Prove that, before exit, the last condition means the full actual visited set is exactly D. Use the reviewed odd-return recognition theorem to derive an odd return index in the correctness proof; do not supply or search for that index operationally.
Each candidate must carry its replay time and captured finite state. Prove chronological order, uniqueness by time, and exact membership characterisation over the inspected prefix.
Handle the empty domain, time zero and an exit coinciding with the cap explicitly. Time zero must not be accepted as an odd return.
This is raw candidate generation. Do not apply C2, test whole-record equality or claim that every generated candidate is compatible with the input record.

4. Use the reviewed bound and prove representative coverage.

Set the public wrapper’s cap to the reviewed bound:
B = projectedStateBound m = m · 2^(7m + 2).
Its inputs must be only the finite domain data; B is computed internally.
For every odd blank return whose visited set is D, use `bounded_representative` to obtain a representative return within B with:

* The same full symbol field.
* The same full visited set.
* The same crossing-parity label at every half-edge.

Prove that this representative appears in the generated candidate list. Derive that the head remains inside D through that return, so stopping at the first exit cannot omit it.
Use the departure-exclusion results for the exit state itself as well as later times. Do not confuse a pending arrival outside D with an admissible candidate.
The bound concerns a representative, not the original return time or index. Make no upper-bound claim about the input’s own return.

5. Connect the candidate list to completed observations.

For an authentic input with a completed reviewed observation, take D from its actual positive list E.
Derive the presentation of the full visited set from the reviewed exploration theorem. Then show that every return compatible with the input data has a generated representative with the same full symbol field, visited set and all crossing labels.
Transport record realisation and both oracle-correctness properties to that representative using the reviewed transport results. Keep the representative’s return index inside the theorem proof.
Also prove soundness in the other direction: each generated snapshot corresponds to an actual odd blank return with visited set E. Compatibility with R remains an additional condition.
The replay asks no external oracle questions and reads no stored-record fields. Do not invent a new external transcript for it.
Show that duplicate removal preserves the intended domain. For different orderings of the same domain, compare decoded candidate contents and times rather than requiring equality of differently indexed table representations.

6. Verify, report and stop.

Use additive modules and only necessary integration edits.
Before any verifier write, protect all 50 existing archives, including `/Users/liamwelsh/Claude/turmite-lean/docs/m6_c2_criterion_evidence`. The baseline is 5,125 signatures, 9,069 kernel records and 358 archive files.
Run the established scratch refusal rehearsal, verifier into a genuinely fresh destination, signature and kernel-record inclusion checks, archive preservation checks and scratch root-verifier comparison. Record every attempt accurately.
Audit the operational definitions for forbidden semantic inputs and classical witness selection. Check especially:

* Both representatives of crossed physical edges.
* Departure versus arrival visitedness.
* The initial axis counter.
* Inspection at the cap.
* First-exit stopping.
* Derived odd-return recognition.
* Representative coverage rather than a bound on the original return.

Write a concise correspondence report distinguishing finite replay, actual-walker correspondence, raw candidate generation, bounded representative coverage and the remaining gaps.
State explicitly that M2 was adopted for this construction, no trajectory was evaluated, C2 has not been operationally applied, and neither U1 nor the remaining candidate-geometry part of U2 is resolved.
Commit only authorised paths, without pushing or amending earlier commits.
Stop before effective C2-domain generation, operational C2 filtering, the complete procedure P, achievement (c), any claim about Λ’s cardinality, empirical execution, residual elimination and Addendum 4.
