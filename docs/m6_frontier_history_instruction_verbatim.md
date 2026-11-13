# Commission — bounded paper-only follow-up: preserve the collision proofs and investigate the actual-history feasibility of a frontier collision (recorded verbatim)

Received 2026-11-13 11:55:57 GMT (the session transcript's stamp on the author's pasted message: 11:55:57.985Z). Recorded 2026-11-13 11:59:38 GMT by the orchestrating session (Claude Fable 5.2), before any substantive work of the milestone. Its clock (`date -u`): at 11:58:02 its first reading and preflight read HEAD `d454abe86c9102e3fa72920211f46f99c97f883f` on `lean/m6-collision-paper-2026-11-13`, repository root `/Users/liamwelsh/Claude/turmite-lean` (`git -C /Users/liamwelsh/Claude/turmite-lean rev-parse --show-toplevel`), 17 lines in the unfiltered working tree (`git status --porcelain=v1`), all `??` (the author's `backups/` and sixteen `docs/postrelease_*` entries; 1,514 entries with `--untracked-files=all`), no staged or modified tracked file, 4,818 tracked files, 68 local branches, four tags, no stash and no upstream; at 11:58:51 it saved the commission text below to a file outside the repository, extracted by script from the session transcript (115 lines, 6,573 bytes, sha256 `4b39a47160ad39f7642e705f1ef380c882f5254985e46017649a517888ce4c73`; a first extraction attempt had failed on an over-strict assertion in its own script, which wrote nothing), and touched its protected-tree marker; at 11:59:01 it created the branch `lean/m6-frontier-history-2026-11-13` from that commit with `git -C /Users/liamwelsh/Claude/turmite-lean switch -c lean/m6-frontier-history-2026-11-13`, alone in its command, after checking the toplevel, HEAD, the absence of modified tracked files and the absence of the branch (69 local branches after it). Between the paste and this record the orchestrating session ran only those commands and the assembly of this file: for this milestone it had read no source, report or scratch proof and had run no Lean. This record is written and placed by the orchestrating session itself — a change from the previous milestones, whose records were placed by the milestone's agent after the orchestrating session's preparation — so that it also precedes that preparation. The commission text below is appended by `cat` from the saved file, not retyped. The record makes no assessment of later conduct; the frontier-history report and the orchestrating session's review carry that.

---

Begin a bounded paper-only follow-up: preserve the collision proofs and investigate the actual-history feasibility of a frontier collision.

Work in /Users/liamwelsh/Claude/turmite-lean from reviewed baseline
d454abe86c9102e3fa72920211f46f99c97f883f.

Confirm HEAD, repository root and the unfiltered working tree. Preserve the author’s untracked material. Create a dedicated branch and record this commission verbatim with the clock before substantive work. Target Git operations explicitly at the repository.

Preserve frozen M6 files, every existing Lean source, definition, theorem statement, script and evidence archive. Keep /Users/liamwelsh/Claude/vant-hunts and /Users/liamwelsh/Claude/Turmites untouched.

No concrete trajectory or candidate evaluation, synthetic example, empirical run, Golly run, extraction, push, tag, amendment or Addendum 4 work is authorised.

1. Preserve the scratch proofs durably.

Create a new archive:
docs/m6_collision_paper_scratch_archive/

Preserve byte-identical copies of:
- orch_probe_ext.lean
- own_q6.lean
- correction_checks.lean
- abs_bound.lean

Use the original files if available. Independently reviewed fallback copies and their hashes are under:
/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/m6-collision-paper-d454abe/

Archive the source bytes as .lean.txt files, retaining original names and paths in a manifest. Include SHA-256 hashes, the repository baseline, pinned toolchain, exact reproduction commands and fresh compilation outputs from a scratch copy.

Record that own_q6.lean contains the orchestrator proof file as an exact prefix. Preserve attribution and distinguish original proof files from generated conformance checks.

These remain archived scratch proofs, not declarations integrated into TurmiteLean. Do not change All.lean, theorem statements, verifier scripts or existing archives. Do not run the full verifier or lake build.

2. Append concise corrections.

Append one labelled section to docs/m6_collision_paper_report.md, preserving all existing bytes.

- Replace the unsupported geometric “equivalently” in §3 with separately stated claims and their logical roles.
- State i ≤ k < j explicitly wherever cells(Γ_k) ⊆ F is asserted.
- Define COR-DET as the reviewed equivalence between DeterminedByData and OddBlankReturnDataInjective.
- Record the disclosed working-tree count and omitted draft-assembly failures, verifying them against the transcript if available and otherwise attributing them to the orchestrator’s review.
- Keep Q6’s semantic decision domains distinct from emitted operational requests.
- Identify the new durable proof archive.

Do not alter the existing evidence or retrospectively promote paper deductions to repository theorems.

3. Fix the mathematical object of investigation.

Start from a frontier pair r < s of odd blank returns:
BlankReturnDataEq r s holds, but the reviewed two-lap slide criterion fails.

Use:
- δ = λ_r + λ_s on half-edges;
- M = changeMask δ on cells;
- the exact Q6 decision witness;
- the common endpoint tiling supplied by full rotor equality.

Keep the node-(7) branch and the node-(11) branch separate. The latter uses H1; do not discard that hypothesis when transferring its domain or fossil role.

The target is whether this frontier configuration can occur in the actual blank history. Certificate consistency alone is insufficient.

4. Investigate its last-contact history.

Use ContactIndex, ContactPersistence and ContactParity to analyse the component of the decision’s other arc.

Fix that component in the common endpoint tiling. Do not identify it with a component in an intermediate tiling without a persistence theorem.

Establish the applicability of the existing last-contact results from the collision facts. Compare the last-contact certificates before r and before s, including their contact witnesses and the combined contactValue bits.

Use the new frontier restrictions to determine what they force about:
- contacts during the intervening interval;
- the earliest possible contact in each decision branch;
- the parity contribution of those contacts;
- compatibility with the common visited set and full stored record.

The target is the combined label bit. Do not require recovery or equality of the contact indices and disjuncts separately unless a new argument justifies that stronger requirement.

Read the appended corrections to the earlier current-data and last-contact reports. Do not repeat their rejected inference that a sufficient historical description is necessary.

If using ContactRequests, first establish an emitted-request premise. Otherwise use the general last-contact theorems and retain a semantic conclusion.

5. Seek a new obstruction, not another restatement.

Attempt to derive an actual-history invariant or incompatibility that rules out the unequal contactValue bits at a frontier pair.

Do not assume:
- equal residual answers;
- unrestricted two-lap closure of collisions;
- reachability of a certified twin;
- persistence of the fixed component throughout the interval;
- iterated corner deletion;
- a global finite cutoff from the bound for one fixed visited set.

A translation of Q6 into last-contact language is useful preparation but is not, by itself, progress on existence.

Deliver one of:
A. A complete paper argument excluding frontier collisions.
B. A substantive new necessary condition or invariant, with its precise remaining gap.
C. The first unsupported implication of this route, explaining why the available results do not supply it.

Do not force verdict B. If the route only reproduces the known ambiguity, say so and stop.

6. Report and stop.

Write a focused report with exact assumptions, timestamps and source citations. Distinguish repository theorems, archived scratch proofs, new scratch-checked deductions, paper deductions and open claims.

Scratch symbolic Lean checks are permitted outside the repository. Record their attempts honestly. Do not begin a new formalisation layer or operational integration.

Authorised repository changes:
- the new scratch-proof archive;
- a new verbatim commission record;
- a new frontier-history report;
- the append-only correction to the collision-paper report.

Reconfirm preservation of the 61 existing archives and their 583 files, and all existing Lean sources and scripts. Commit only authorised paths, locally, without pushing or amending.

Stop after the paper verdict. No empirical execution, residual-elimination claim or Addendum 4.
