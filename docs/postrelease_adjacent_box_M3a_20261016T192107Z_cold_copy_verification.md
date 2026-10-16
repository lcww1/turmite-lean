# Cold-copy verification — 20261016T192107Z

**BLOCKED at the first prerequisite.** The accepted M2 PASS is unchanged; no fresh M3a mathematical verification PASS is claimed.

The exact proposed tree was extracted from the immutable v3 archive and overlaid only with the one approved tracked edit and all 439 explicitly proposed additions. It contains **3,863 regular files, 250,058,625 bytes**. The complete candidate file set and SHA-256 map match the proposal before testing and remain identical after the failure (`cold_copy_before.json`, `cold_copy_after.json`). No symlink, Git metadata, inherited `.lake` or build cache is present. The candidate is under `.lake/maintenance_adjacent_box/M3a_20261016T192107Z/cold_release`; its location is provenance, not a required executable-source path.

One command ran from this isolated candidate, with Git discovery restricted to the candidate's parent:

| Check | Expected exit | Actual exit | Result |
| --- | --- | --- | --- |
| Required immutable main-41 execution-plan input | 0 | 1 | BLOCKED: FileNotFoundError |

The exact command, working directory, time, exit and output SHA-256 are in `cold_copy_verification_summary.json`. Full stdout/stderr are in `cold_prerequisite.txt`, SHA-256 `b4cfd56e4925df41367833e555390a64cb43af73ee5bd7f4e9bc4635396a7934`.

The missing input is `.lake/phase3_release/20261015T224211Z/committed_snapshot/.lake/closure_audit/verification_summary.json`, required SHA-256 `d48fdcc86310ceb2d81728aa25abec17f7a1a9eac8a0dd915b7b4c3e97fb9d0b`. It is an ignored original-worktree artifact; there is no byte-identical file in the payload and no proposed generator supplies it. The unchanged accepted M2 P3 helper reads and pins that exact input before using its 41-command plan. Reusing the original ignored file would defeat the cold-copy requirement.

## Fresh versus historical coverage

| Required release verification | Fresh M3a coverage |
| --- | --- |
| Default and aggregate builds | NOT RUN |
| Independent exact signature/telescope and physical controls | NOT RUN |
| Baseline/candidate types, values, binders and dependencies | NOT RUN |
| 801 theorem/binder audit and 3,657 foundation records | NOT RUN |
| 41 main verification checks | 0/41 |
| 59 archived verification checks | 0/59 |
| Frozen 738 signatures / 1,552 records / 2,114 Phase II records | NOT RUN |
| Negative scanner, foundation, universe and identifier controls | NOT RUN |
| Proposed-file and tracked-edit Git whitespace checks | NOT RUN |
| Approved 1,593,339-byte reference prefix and five fixed files | NOT RUN |

The original M2 run completed 41/59 coverage, with the archive wrapper shared once, and all associated theorem, binder, foundation, physical and reference checks. Its reports/logs/hashes remain unchanged. They are historical acceptance evidence only. This M3a run has no completed suite and therefore no double-counting of an archive wrapper.

Static consumer/setup observations and the exact missing dependency are recorded in `dependency_review.json`. The release plan must preserve the sole approved theorem exception, duplicate-sensitive foundation checks and all original unrelated-declaration comparisons. No mathematical or verification criterion was changed to work around the failure.

No downstream check, repair, staging or release action was attempted after this first failure. Final repository preservation accounting is separate from these unrun mathematical suites. The living manuscript suffix was neither read nor constrained in M3a; both reference trees remained untouched.
