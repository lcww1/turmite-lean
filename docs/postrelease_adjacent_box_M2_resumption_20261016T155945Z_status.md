# M2 resumption — final status

**BLOCKED — M2 remains incomplete.** Run `20261016T155945Z`.

| Stage | Status |
| --- | --- |
| Original M2.1 / M2.2 | Historical PASS; accepted, not rerun |
| Required verifier repair / compatibility checkpoint | BLOCKED |
| Fresh M2.3 | NOT RUN |
| M2.4 | NOT RUN |

The preparation script failed before applying the authorised inspector substitutions because it counted overlapping substrings incorrectly. The agent then incorrectly allowed the checkpoint to start. It compiled the unchanged helper and reproduced the original API failure. This is an agent preparation/sequencing error, not a new mathematical defect. The original helper bytes were saved, all new diagnostics were retained, and work stopped. No helper or mathematical-source edit occurred during this resumption.

See `postrelease_adjacent_box_M2_resumption_20261016T155945Z_verifier_repair.md` and `postrelease_adjacent_box_M2_resumption_20261016T155945Z_comparison.md` for provenance and exact outcomes. The evidence directory is `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence`. `preparation_failure.json` distinguishes the initial assertion from the subsequent reproduced compile failure. The checkpoint summary's misleading automatic command label is explicitly explained rather than silently renamed.

Branch remains `maintenance/adjacent-box`, HEAD `dbeaf12ec4b9ea21edd35af4c630466b9eb60022`. All v1/v2/v3 tag objects and targets and the Git index remain unchanged. All 33 previously untracked paths retain their original hashes, including every M1/M2 report, regression, driver and failed inspector. All 3,423 other original release files are unchanged in the working tree; the sole tracked change remains the already approved adjacent-box source substitution, SHA-256 `82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac`. The immutable v3 payload remains unchanged.

New outputs are confined to these uniquely named reports, the new evidence directory and ignored scratch export. `path_inventory.json` enumerates every current modified/untracked/staged path; `file_hashes.json` records the exact new and preserved input hashes. Nothing is staged. There was no commit, tag, issue, push, merge, rebase, reset, cleanup, M3 or archive preparation. Neither protected reference tree was written or used for command execution, and no restriction was imposed on the living manuscript suffix.

Stop for human review. The intended two-expression compatibility repair and all remaining verification gates are still outstanding.
