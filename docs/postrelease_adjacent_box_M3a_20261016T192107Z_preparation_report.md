# adjacent_box v3.0.1 maintenance archive preparation — 20261016T192107Z

**M3a BLOCKED. M2 remains accepted PASS.** A precisely scoped 3,863-file candidate was constructed and hash-checked, but the first cold-copy verification prerequisite failed because an ignored historical input is absent from the payload. No cold build or downstream audit was run, and no repair was made after the failure.

## Frozen state and mathematical contract

Branch `maintenance/adjacent-box`, HEAD `dbeaf12ec4b9ea21edd35af4c630466b9eb60022`, clean index and all three annotated archival tags matched the approved starting point. The future tag `truchet-lean-v3.0.1-adjacent-box` was absent; it was not created. All 3,424 v3 committed blobs are preserved. The working tree retains only the previously authorised mathematical edit to `TurmiteLean/Phase3/GammaReturnBoxExamples.lean`, SHA-256 `82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac`. No existing file was edited during M3a.

The accepted inspector and comparison driver remain hashes `3d2764d40986f1c3190a4f78fb7968d933d827bf7596269269ec275700557e11` and `6783e206d14979df1ec7a9884137f2593adea8ab6453416f665bd53c58a83b0b`. The accepted UTF-8-compatible P1 harness is retained unchanged with hash `7098e389305acb28412d450be2134092366360cd824dc1599ab9497c65b5207a`.

The required theorem is `TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box`, with only explicit `i : Fin 4` and `hi : adjacentGammaFlag i = true` binders, no implicit caller-supplied STAR proof, and `GammaStarExamples.adjacent_star_positive` in both STAR positions. The exact accepted before/after types, binders, direct dependencies and values are copied byte-for-byte into `approved_mathematical_delta.json`; these are accepted M2 evidence, not a new cold-copy kernel audit.

| Inspector structural fingerprint | Original v3 | Accepted candidate |
| --- | --- | --- |
| Type | `3888142000` | `604270745` |
| Proof/value | `3761314480` | `640040904` |

Only the documented theorem changes. Its two recursively added dependencies are `TurmiteLean.Phase3.GammaStarExamples.adjacent_cell_cover` and `TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive`; none is removed and no original dependant changes. No new mathematical edit is proposed. The allowed foundations remain `propext`, `Classical.choice`, `Quot.sound`; all 801 theorem/binder checks and 3,657 frozen-record comparisons remain mandatory in the release plan.

## Inclusion and exclusion decision

The provisional payload retains all 439 pre-existing M1/M2 untracked files, plus the one tracked mathematical correction and all 3,423 otherwise unchanged v3 files. It contains 3,863 files and 250,058,625 bytes. There are exactly 440 proposed staging entries: one modification and 439 additions, whose total added size is 139,547,447 bytes.

Release-critical code includes the exact-signature/telescope helper, physical controls, the actual inspector and comparison driver under `scripts/maintenance/`, plus the accepted UTF-8 run's interface tests, foundation tests and P1/P2/P3 launchers. Release-critical evidence includes its final reports, command manifest, raw declaration graphs, all-theorem binder records, exact mathematical delta, dependency inventories, scanner controls and hash/preservation inventories.

All earlier failed attempts are also proposed for retention, including original failure reports, raw compiler/Python logs, ordered-foundation discrepancies and BLOCKED statuses. They explain the history of the audit tooling and show that failed checkpoints were not silently reclassified. Redundant raw declaration outputs are retained as exact historical evidence. The additions contain 17 text audit files over one million bytes; the largest is 8,918,487 bytes. This size/provenance choice is explicit and subject to human review.

All 88,493 initially ignored paths, totalling 3,775,531,873 regular-file bytes, are excluded from the payload. Their initial path/hash inventory is retained for review. This includes compiler caches, all old temporary exports and ignored historical scratch. Git internals and both protected reference trees are excluded. No untracked file was assumed disposable; all 439 are retained. All newly created M3a documents and diagnostics are review-only and explicitly outside this blocked candidate proposal, so the exact candidate remains a finite tree without self-referential manifest hashes. Regenerate this proposal after resolving portability; it is not an approved final release manifest.

## Scope and security observations

The full proposed tree has no unexpected symlink or case/Unicode-normalised filename collision. The high-confidence private-key, GitHub-token, OpenAI-project-token and AWS-key patterns found no matches. This is a scoped pattern check, not a general guarantee that arbitrary text cannot contain sensitive information. No hard-coded local absolute path was found in proposed Python/shell source. Historical reports, JSON records and command logs retain local paths as provenance; these were identified rather than rewritten.

There is no new large binary. The only new binary-classified file is the intentional two-byte invalid-UTF-8 negative fixture, retained as test data. Detailed results are in `scope_security_review.json`. No remote operation was performed; only local origin configuration was read.

## Cold-copy failure and stopping point

The candidate contains exactly the manifest file set, with every hash checked before the prerequisite test and unchanged afterwards. It contains no `.git`, no `.lake` and no inherited compilation cache. Git discovery was capped at its parent to prevent accidental reuse of the original repository.

The required 41-command execution-plan file `.lake/phase3_release/20261015T224211Z/committed_snapshot/.lake/closure_audit/verification_summary.json` is not in any proposed file, and no payload file has its required SHA-256 `d48fdcc86310ceb2d81728aa25abec17f7a1a9eac8a0dd915b7b4c3e97fb9d0b`. The accepted M2 main-suite helper reads that exact ignored input. The cold prerequisite therefore exited 1 instead of 0 with `FileNotFoundError`. No committed/proposed bootstrap currently supplies it.

This first failure was preserved and execution stopped. No missing input was copied from ignored scratch to make the cold test pass; no acceptance assertion was bypassed. Static review also identified fresh-v3-tar/setup and maintenance-worktree Git-state assumptions, documented as unexecuted obligations in `dependency_review.json`. A reviewed packaging/bootstrap step is required before a new rehearsal; no speculative portability repair was implemented.

## Verification coverage and review artifacts

M3a performed source/hash/tag/index preflight, payload scope/security review, cold construction, pre/post 3,863-file hash equality and one failed prerequisite. Cold coverage is **0/41 main checks and 0/59 archived checks**. Builds, signature/telescope/physical controls, fresh 801-theorem audit, reference-prefix/five-file checks and applicable Git whitespace checks were NOT RUN after the failure. Accepted M2 already passed those mathematical suites; that historical result is preserved and is not counted as fresh M3a verification.

Canonical provisional staging-manifest SHA-256: `8c3e0edec6f6477b0cd2341826bc10ebef854c102e1fa67b35a549b8d5dd3807`. See the exact staging manifest, cold-copy verification report, release-integrity statement and proposed messages for the other four requested review deliverables. No staging, commit, tag, push, GitHub issue or M3b work occurred.
