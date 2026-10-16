# Final preservation and status — 20261016T164831Z

**M2 BLOCKED. O0 PASS; fresh M2.3/O1 PASS; M2.4/O2 BLOCKED.** The foundation-order repair succeeded. The first unexpected M2.4 failure was retained and execution stopped.

## Completed work

Only foundation-comparison logic in `scripts/maintenance/verify_adjacent_box_M2.py` changed during this run. The parser, raw ordered outputs, allowed foundations, theorem/dependency rules and existing mathematical sources were preserved. All 14 isolated controls passed with their expected exits. Fresh independent baseline/candidate inspection completed the 3,741-constant comparison, all 801 theorem/binder controls, generated/private inventory checks and all 28 module/universe controls. Foundation membership differences and duplicate records are zero; the 2,495 historical raw-order differences remain documented.

The candidate default and aggregate builds passed. The archived auditor then matched the metadata string `"axiom"` at line 48 of the unchanged maintenance inspector. The archived audit completed only four of 59 commands before failing. The complete M2.4 suite, additional 41-command coverage, final Git whitespace check and final reference checks were not run. No additional repair was attempted.

## Preservation

| Item | Final evidence |
| --- | --- |
| Branch | `maintenance/adjacent-box` |
| HEAD | `dbeaf12ec4b9ea21edd35af4c630466b9eb60022` |
| Immutable release blobs | 3,424 verified against original payload hashes |
| Original working files | 3,423 byte-identical; one pre-existing authorised source substitution |
| Approved mathematical-source hash | `82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac` |
| Unchanged inspector hash | `05640338ac107cf31bd7df94d4a1d6c102a235a6c57071d5bde30133ddacff65` |
| Driver before | `936380a1109da510d52ad77f087c88d2198e51889f641c415ce14daa99b71963` |
| Driver after | `6783e206d14979df1ec7a9884137f2593adea8ab6453416f665bd53c58a83b0b` |
| Initial untracked files | 83; 82 unchanged, driver is the sole authorised exception |
| Index SHA-256 | `eca5cebebf1e892c44b75424e421f74a22ddbdee6edd550fa3d2936029006de5` |
| Staged paths | None |
| Remote | `https://github.com/lcww1/turmite-lean.git`, unchanged |

The original driver bytes are retained in `driver_before_orderfix.py.txt`; the exact minimal change is `foundation_orderfix.diff`. All historical M1/M2 reports, BLOCKED records, manifests, failure logs and tracked verification evidence retain their preflight contents. The original 41- and 59-command audit summaries retain hashes `d48fdcc86310ceb2d81728aa25abec17f7a1a9eac8a0dd915b7b4c3e97fb9d0b` and `f1594500f6212d5ae0e6aa188b3c878063765280186b39f0afd4aa84fd4ddc02` respectively. These historical PASS records are not treated as fresh M2.4 results.

| Annotated tag | Object | Commit target |
| --- | --- | --- |
| `truchet-lean-v1.0-A-C2` | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |
| `truchet-lean-v2.0-D1-D4b` | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |
| `truchet-lean-v3.0-D5a-D5b5b` | `edc6024be8d8cffe23acdc600d034417af9c8522` | `dbeaf12ec4b9ea21edd35af4c630466b9eb60022` |

All tag objects and targets are unchanged. No staging, commit, tag, push, issue, cleanup, archive preparation or M3 work occurred. Neither protected reference tree was modified and no command was executed inside either tree. No whole-file or append-only condition was imposed on the living manuscript suffix. The additional reference-prefix gate was not run after the scanner failure.

## Review files

- `postrelease_adjacent_box_M2_orderfix_20261016T164831Z_driver_change.md`: precise comparison change, before/after hashes and diff.
- `postrelease_adjacent_box_M2_orderfix_20261016T164831Z_regression_matrix.md`: all isolated expected exits.
- `postrelease_adjacent_box_M2_orderfix_20261016T164831Z_M2_3_comparison.md`: complete fresh declaration, binder, universe, foundation and dependency results, including exact changed types.
- `postrelease_adjacent_box_M2_orderfix_20261016T164831Z_M2_4_verification.md`: actual execution, first failure and unrun gates.
- `postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/post_failure_preservation.json`: post-stop immutable and Git accounting.
- `postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/path_inventory.json`: exact final tracked/staged/untracked paths and ignored scratch locations.
- `postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/command_log.json`: executed verification commands and output hashes.
- `postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/file_hashes.json`: final current-run reports/evidence SHA-256 inventory; it excludes itself to avoid self-reference.

The new reports are written without trailing whitespace. This formatting property does not constitute the unrun Git whitespace gate or a full M2.4 PASS. Further inspector/scanner compatibility work requires a new reviewed scope. Stop for human mathematical and integrity review.
