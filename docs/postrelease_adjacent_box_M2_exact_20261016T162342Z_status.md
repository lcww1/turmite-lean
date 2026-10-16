# Exact-repair M2 final status

**M2 BLOCKED at M2.3. M2.4 NOT RUN.** Run `20261016T162342Z`. Stop for human review; no further gate or driver correction was attempted.

| Stage | Status |
| --- | --- |
| Historical M2.1 / M2.2 | Accepted PASS; original evidence unchanged |
| Exact two-line inspector repair | Applied; compatibility and determinism PASS |
| Fresh M2.1 / M2.2 rechecks | PASS |
| Fresh M2.3 | BLOCKED at the unchanged frozen-foundation record equality |
| M2.4 | NOT RUN |

The exact inspector repair succeeded: original SHA-256 `36dab4d6f9313895738e12e46efc1ac8a72201fccef38b575223c23e5d0972ac`, repaired SHA-256 `05640338ac107cf31bd7df94d4a1d6c102a235a6c57071d5bde30133ddacff65`. Only the two authorised full-line hash-to-string expressions changed. The old bytes, two-line diff and deterministic cold-baseline outputs are retained. The mathematical source stayed at its approved SHA-256 `82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac` throughout this run.

The fresh full graphs contain all 3,741 original project constants, including 1,543 archived-prefix Phase III constants and 12 private auxiliaries. Before the failure, type/body/dependency comparisons found only the approved adjacent-box change and no original dependant or extra hypothesis elsewhere. Its recursive closure gains exactly the independent positive STAR certificate and its adjacent-cell-cover lemma. Both fresh regression gates passed.

The unchanged maintenance driver then compared Lean-ordered foundation lists with Python-string-ordered frozen lists. There are 2,495 list-order mismatches among 3,657 records, with no membership differences. The assertion failed, so M2.3 remains BLOCKED. The subsequent 801-source/binder sweep and universe controls were not reached, and M2.4 was not run. No test, allowlist or frozen inventory was changed to produce PASS.

Reports and evidence:

- `postrelease_adjacent_box_M2_exact_20261016T162342Z_verifier_repair.md` — exact repair, hashes, direct compilation and determinism.
- `postrelease_adjacent_box_M2_exact_20261016T162342Z_comparison.md` — fresh full types, body fingerprints, dependency delta, exact failure and pending work.
- `postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/` — raw checkpoint/baseline/candidate outputs, command records, discrepancy inventory and preservation records.

Only provenance/report preparation followed the stop. `post_failure_preservation.json` confirms all 3,424 immutable v3 payload files remain preserved, with 3,423 unchanged in the working tree and only the previously approved tracked source substitution. All 47 other initial untracked paths remain byte-identical; the remaining initial path is the exactly authorised inspector repair, whose original bytes were separately retained. All original M1/M2 reports, previous failed runs, archived inventories and earlier 41+59 audit summaries remain unchanged.

Branch remains `maintenance/adjacent-box`, HEAD `dbeaf12ec4b9ea21edd35af4c630466b9eb60022`. The Git index, origin and all three annotated archival tag objects/targets are unchanged. Nothing is staged. No commit, tag, issue, push, merge, rebase, reset, cleanup, M3 or archive preparation occurred. Neither protected reference tree was written or used for command execution; no whole-file or append-only condition was imposed on the living manuscript suffix. The unrun M2.4 reference checks are not claimed as completed.

`path_inventory.json` lists every modified/staged/untracked path; `file_hashes.json` hashes every new report/code/evidence file and the preserved inputs. These are verification records, not an archival staging plan. A separate authorisation would be needed to correct the driver ordering comparison and resume the outstanding gates using fresh outputs.
