# Commission — bounded paper-only milestone: actual-return collisions and the remaining determination question on R (recorded verbatim)

Received 2026-11-10, as the orchestrating session dates it (its clock: the commission arrived after its 2026-11-09 23:45:44 GMT clock entry that ended its relay of the previous milestone and before its 2026-11-10 20:04:48 GMT save — no arrival timestamp exists, so the arrival date itself is not established; the orchestrating session wrote the commission file and its clock read 20:04:48 GMT immediately after the save; its preflight at 20:05:06 GMT read repository root `/Users/liamwelsh/Claude/turmite-lean`, HEAD `6744f532c0df32fb6ab09de5baded5f3211a857f` on `lean/m6-c2-recovery-2026-11-09`, with no modified or staged tracked file, 17 untracked entries in normal mode (all `??`: `backups/` and sixteen `docs/postrelease_*` entries), 1,514 entries with `--untracked-files=all`, 4,685 tracked files, 62 local branches before the new one, four tags, no upstream, and the milestone's three destinations (`docs/m6_actual_return_collisions_instruction_verbatim.md`, `docs/m6_actual_return_collisions_report.md`, `docs/m6_actual_return_collisions_evidence`) absent; it touched its protected-tree marker at 20:05:28 GMT and by 20:05:33 GMT had hashed the baseline — the 57 evidence archives (the verifier's 56 `historical` entries plus `docs/m6_c2_recovery_evidence`), 477 files, with no untracked entry inside them, and the 4,685 tracked files; it read, and did not regenerate, the baseline counts in `docs/m6_c2_recovery_evidence/verify_parity_output.txt` (line 192 "Prepared signatures for 6022 named parity-certificate declarations.", line 194 "Kernel dependency audit passed for 10608 parity-certificate declarations."); its one read-only scratch probe through `lake env lean`, run from inside the repository, finished at 20:21:53 GMT (`lean --version` 4.34.1; `#check`, `#print`, one `#print axioms` and four statements elaborated as propositions, no proof)); recorded 2026-11-10 20:32:48 GMT, before any other work of the milestone, with branch `lean/m6-actual-return-collisions-2026-11-10` checked out at commit 6744f532c0df32fb6ab09de5baded5f3211a857f. The milestone's agent confirmed that commit as HEAD on branch `lean/m6-actual-return-collisions-2026-11-10`, with repository root `/Users/liamwelsh/Claude/turmite-lean` (`git -C /Users/liamwelsh/Claude/turmite-lean rev-parse --show-toplevel`), at 2026-11-10 20:30:37 GMT (the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; 1,514 entries with `--untracked-files=all`; 4,685 tracked files); before that preflight, in a command that printed no clock time, it had read the commission file in full and confirmed its 93 lines and sha256 (its first clock entry, 20:30:31 GMT, followed); at 20:30:45 GMT it confirmed an empty index and no modified tracked file, that the branch has no upstream, four tags and 63 local branches, and that `lake env lean --version`, run inside the repository, printed `Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)` (the pin in `lean-toolchain` is `leanprover/lean4:v4.34.1`); at 20:30:59 GMT it checked that none of the three destinations existed and confirmed the recovery report's 34,164 bytes, 354 lines and sha256 (1bcbcc1ae658de40630ea6067f51a62d2df223a82ae5cc99bd023e9aa4b1084b); between 20:31:18 and 20:31:21 GMT, with `shasum -a 256 -c` run from inside the repository against the orchestrating session's lists, it found the 477 archive files and the 4,685 tracked files unchanged (0 failures in each); and at 20:31:48 GMT it read the same lines 192 and 194 and the branch's reflog entry. The dedicated branch was created by the orchestrating session, not by the milestone's agent: it created `lean/m6-actual-return-collisions-2026-11-10` from that commit (the HEAD of `lean/m6-c2-recovery-2026-11-09`) at 2026-11-10 20:05:42 GMT (the reflog entry reads `branch: Created from HEAD`) with `git -C /Users/liamwelsh/Claude/turmite-lean switch -c lean/m6-actual-return-collisions-2026-11-10`, alone in its own command, after checking the toplevel, HEAD, the absence of modified tracked files and the absence of the branch (63 local branches after it), because the permission classifier refuses agents' branch commands; the milestone's agent ran no branch command. This agent never read, listed, wrote or ran anything in either protected tree (`/Users/liamwelsh/Claude/vant-hunts`, `/Users/liamwelsh/Claude/Turmites`). The record was written in the milestone's scratch directory at 2026-11-10 20:32:48 GMT and placed in the repository with one `cp`. The commission text below is appended by `cat` from the file supplied by the orchestrating session (93 lines, sha256 a3f5ae95548c62b8af6ac8e51ce32885f734a70a944120dc9fe3636dedf5519c), not retyped.

---

Begin a bounded paper-only milestone: actual-return collisions and the remaining determination question on R.

Work in /Users/liamwelsh/Claude/turmite-lean from reviewed baseline
6744f532c0df32fb6ab09de5baded5f3211a857f.

Confirm HEAD, repository root and the unfiltered working tree. Preserve the author’s untracked material. Create a dedicated branch and record this commission verbatim with the clock time before substantive work. Target Git operations explicitly at the absolute repository path.

Preserve all Lean definitions and statements, scripts, frozen M6 files and evidence archives. Keep /Users/liamwelsh/Claude/vant-hunts and /Users/liamwelsh/Claude/Turmites untouched. Continue M1 and M2 within their recorded scope.

1. Append two corrections to the recovery report.

Preserve its existing bytes.

Clarify §D’s threshold claim. Separate:
- the existential sufficient search limit used inside the termination proof;
- the stopping fuel actually returned by c2LabelSearch;
- the certified stability of the captured readout at every larger fuel;
- under DeterminedByData, the returned fuel’s role as a recovery threshold;
- executable representation and elementary-step accounting, which remain separate.

Cite c2LabelSearch_eventually_found, c2LabelSearch_found_least,
c2LabelSearch_found_stable and determinedByData_c2LabelSearch_selection.
Do not describe the returned fuel as merely a supplied adequacy witness.
Do not claim an extracted total program or an elementary-step bound.

Correct the report’s one-Bash-call-per-message claim using the orchestrator’s disclosed exception. Verify it against the original transcript if available; otherwise attribute it explicitly to the orchestrator’s review. Do not imply that a memory-only correction repaired the repository report.

2. State the remaining dynamical question precisely.

Start from the unchanged DeterminedByData quantifiers: two independent odd blank-return indices, one stored record and representative half-edge, and equal correct restricted oracle functions.

Derive, rather than assume, the bridge from those hypotheses to equal full rotor fields, equal visited sets and equal stage records. Identify the exact existing lemmas and any missing bridge.

Use blank_returns_classification and certificate uniqueness to formulate the corresponding actual-return obstruction:
can such two returns have different crossing labels, equivalently a nonzero actual label difference?

Check whether this is also equivalent to different full symbol fields under the same hypotheses. Supply the argument in both directions, or identify the precise missing lemma.

Distinguish a certified alternative from an actual return of the blank trajectory. The existing admissible-change classification alone establishes no reachability.

3. Investigate the interval between the two actual returns.

Order the indices and use their actual return times. Analyse what equality of endpoint visited sets implies throughout the intervening walk, checking the repository’s visitedness and head-position conventions.

Express the label difference through actual crossing-counter increments over that interval. Determine what additional constraints follow from equal endpoint rotor fields, equal stored records, odd return parity and reflection.

For each proposed constraint, state whether it is:
- already kernel-checked;
- a new paper deduction with a complete argument;
- or an unproved candidate lemma.

Focus on constraints arising from actual chronological evolution. Do not present another consequence of the certificate axioms as a new reachability invariant.

Do not infer equality of full walker states from equality of permitted data. Do not infer a bound on the actual return index from the finite representative bound.

4. Assess both directions honestly.

A positive route must exclude every nonzero admissible difference realised by two actual returns with equal permitted data.

A negative route must establish two actual odd blank returns with equal permitted data and different labels.

A realised single mirror-pair twin would suffice for a negative result, but excluding individual twins does not exclude simultaneous changes on several mirror pairs. Keep this distinction explicit.

The finite C2 search characterises compatible labels; its existence does not establish that every completed label set is a singleton.

Do not evaluate the search, candidates or trajectories to decide between the routes.

5. Recommend one next theorem.

Produce a concise report identifying the most useful bounded next Lean target, with:
- an exact proposed statement and all hypotheses;
- its dependency chain to existing declarations;
- the genuinely new dynamical content;
- a proof outline;
- and the first unresolved step.

Prefer a theorem that adds a constraint on actual returns. If no justified proof route emerges, report that obstruction plainly. Do not manufacture a formalisation milestone from a restatement of the open question.

Label all new arguments as paper deductions or conjectures until kernel-checked.

6. Verify, commit and stop.

This milestone is paper-only. Authorise only the new verbatim record, the new report and the append-only recovery-report correction.

Confirm that all other tracked files and all 57 evidence archives
(477 files) remain unchanged. The current baseline is 6,022 signatures
and 10,608 kernel records.

Do not run either repository verifier or regenerate evidence. Read-only declaration checks and scratch type-checking probes are permitted using the pinned toolchain from the correct working directory. Keep generated material outside the repository.

Commit only the authorised paths. Do not push, tag or amend.

Stop before Lean implementation, concrete trajectory or candidate evaluation, synthetic examples, Golly, extraction, empirical runs, U1 implementation, selector integration into M6/M7, residual elimination or Addendum 4.
