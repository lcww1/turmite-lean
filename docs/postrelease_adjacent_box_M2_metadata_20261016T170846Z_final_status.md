# Final M2 status and preservation — 20261016T170846Z

**M2 BLOCKED at P1. P0 PASS; fresh P2/M2.3 and P3/M2.4 NOT RUN.**

The authorised inspector output label was changed from `"axiom"` to `"primitiveDecl"` in exactly one line. All other inspector bytes, the `.axiomInfo` constructor and project-primitive rejection guard are unchanged. An independent cold baseline aggregate build passed, and direct execution of the repaired Lean inspector passed. My new compatibility harness then passed bytes into the existing text parser, causing a `TypeError` before any old/new comparison. The run stopped and the harness was not repaired or rerun.

| Gate | Actual outcome |
| --- | --- |
| P0 integrity and consumer review | PASS |
| P1 cold baseline aggregate build | PASS, exit 0 |
| P1 direct repaired inspector execution | PASS, exit 0 |
| P1 normalised old/new output comparison | BLOCKED before comparison; parent harness exit 1 |
| P1 candidate export and targeted scanner controls | NOT RUN |
| Fresh foundation-driver regressions and P2/M2.3 | NOT RUN |
| P3/M2.4 59 archived and 41 main commands | NOT RUN |
| P3 explicit inventory, final Git whitespace and reference checks | NOT RUN |

The P1 machine summary's compilation flag remains false because the assignment follows the failed parse; its actual inspector command record has exit 0. The original summary is retained unchanged, with this distinction explained in `P1_failure_diagnosis.json`. Successful compilation does not establish the required compatibility equivalence. The earlier M2.3 PASS remains historical evidence only.

## Final preservation accounting

| Item | Result |
| --- | --- |
| Branch | `maintenance/adjacent-box` |
| HEAD | `dbeaf12ec4b9ea21edd35af4c630466b9eb60022` |
| Immutable v3 release blobs | All 3,424 verified against preflight hashes |
| Original working files | 3,423 unchanged; only the previously approved theorem-source edit differs from v3 |
| Approved theorem-source hash | `82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac` |
| Inspector before | `05640338ac107cf31bd7df94d4a1d6c102a235a6c57071d5bde30133ddacff65` |
| Inspector after | `3d2764d40986f1c3190a4f78fb7968d933d827bf7596269269ec275700557e11` |
| Unchanged foundation-comparison driver | `6783e206d14979df1ec7a9884137f2593adea8ab6453416f665bd53c58a83b0b` |
| Pre-existing untracked files | 182; 181 unchanged, inspector is the sole authorised change |
| Git index SHA-256 | `eca5cebebf1e892c44b75424e421f74a22ddbdee6edd550fa3d2936029006de5` |
| Staged paths | None |
| Origin remote | `https://github.com/lcww1/turmite-lean.git`, unchanged |

All previous reports, raw logs, failure statuses, inventories and manifests retain their preflight contents. The previous run's SHA-256 inventory remains `793cf38b3d4dbf7b491338c574b411033b550869930c3772d4e6d0aa78af0a27`. Historical 41/59 audit summaries retain their recorded hashes. The original inspector bytes and exact minimal diff are preserved in the new evidence directory; no historical evidence was silently updated.

| Annotated archival tag | Object | Commit target |
| --- | --- | --- |
| `truchet-lean-v1.0-A-C2` | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |
| `truchet-lean-v2.0-D1-D4b` | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |
| `truchet-lean-v3.0-D5a-D5b5b` | `edc6024be8d8cffe23acdc600d034417af9c8522` | `dbeaf12ec4b9ea21edd35af4c630466b9eb60022` |

No protected reference tree was written to and no command was executed inside either tree. The living manuscript suffix was not read, hashed or constrained. The approved prefix and five fixed-reference hash checks were not reached; no fresh reference-preservation PASS is claimed.

No staging, commit, tag, push, GitHub issue, cleanup, archive preparation or M3 work occurred. Post-stop file/Git accounting is provenance evidence only and does not substitute for unrun P1–P3 verification.

## Deliverables

- `postrelease_adjacent_box_M2_metadata_20261016T170846Z_compatibility.md`: consumer analysis, exact one-line diff, compilation evidence and first failure.
- `postrelease_adjacent_box_M2_metadata_20261016T170846Z_M2_3_results.md`: fresh M2.3 NOT RUN and full remaining obligations.
- `postrelease_adjacent_box_M2_metadata_20261016T170846Z_M2_4_verification.md`: M2.4 NOT RUN, including the unrun 59/41 suites and reference/whitespace gates.
- `postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/command_manifest.json`: search and P1 command records, expected/actual exits and original output hashes.
- `postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/P1_harness_failure_terminal.txt`: preserved terminal failure excerpt.
- `postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/post_failure_preservation.json`: exact preservation results.
- `postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/path_inventory.json`: complete tracked/staged/untracked inventory and ignored scratch locations.
- `postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/file_hashes.json`: new reports and evidence hashes, excluding itself.

Stop for human review of the failed new harness. The old/new inspector compatibility comparison and every later fresh verification gate remain outstanding.
