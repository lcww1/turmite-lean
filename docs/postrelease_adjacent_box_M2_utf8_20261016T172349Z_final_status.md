# Final M2 status and preservation — 20261016T172349Z

**M2 PASS.** The explicit UTF-8 interface correction passed its isolated test. Fresh P1, complete M2.3 and complete M2.4 then passed sequentially. No unexpected failure occurred; every negative control returned its predeclared expected rejection.

## Exact correction

The failed original harness and all failed evidence remain unchanged. Only a fresh harness copy was corrected, changing `return data` to `return data.decode('utf-8')`. This retains the original raw subprocess bytes and hashes while returning strict UTF-8 text to the existing parser. All other harness bytes and verification criteria are identical. The preserved failed harness hash is `6d92d9a6978f321f016eeccf4083d302b3a5b9ba374d81aa87be9f4ab724beca`; the corrected fresh-copy hash is `7098e389305acb28412d450be2134092366360cd824dc1599ab9497c65b5207a`.

The isolated interface test passed a Unicode `Γ` record through the actual helper/parser boundary and checked the original raw bytes/hash. Two predeclared negative controls reproduced the old bytes/text error and confirmed strict invalid-UTF-8 rejection. These expected failures are passing tests, not unexpected gate failures.

## Fresh gate results

| Gate / coverage | Result |
| --- | --- |
| Fresh preflight preservation | PASS |
| Small isolated interface controls | All three expected outcomes |
| P1 old/new baseline comparison | All 6,342 records agree after only permitted three-label normalisation |
| P1 old/new candidate comparison | All 6,342 records agree after the same normalisation |
| P1 unchanged archived scanner | Repaired inspector accepted; real forbidden declaration rejected |
| Foundation-comparison regressions | All 14 expected outcomes |
| Fresh M2.3 | PASS; all 801 theorem/binder checks, 3,741 original constants and 3,657 frozen foundation memberships |
| Fresh M2.4 archived audit | All 59 commands PASS |
| Fresh M2.4 main coverage | All 41 checks PASS; 40 new direct commands plus same-run archive wrapper |
| Git tracked-diff whitespace check | PASS |
| Approved immutable reference prefix and five fixed files | PASS |
| Final source, history, index, tag and evidence preservation | PASS |

The candidate has exactly the previously approved `adjacent_box` signature correction, with explicit `i`/`hi` binders and the existing closed positive STAR proof. Only its documented type/value fingerprint and dependency changes occur; precisely the two approved certificate dependencies are added recursively, none removed, and no original dependant changes. Foundation membership differences and duplicate records are zero. All generated/private inventory, universe, unknown-identifier and 50 physical-certificate controls completed.

The 738 original signatures, 1,552 original dependency records and 2,114 Phase II records were verified against their frozen outputs. All 1,543 Phase III prefix records and 1,169 named statements were accounted for, with the sole approved signature exception; the complete 3,657-record combined kernel audit remains byte-identical to its frozen baseline. No inventory was rewritten. The permitted foundations remain `propext`, `Classical.choice`, `Quot.sound`.

The approved 1,593,339-byte manuscript prefix has SHA-256 `f966129c1bcb4917a576b0a7b148a74f314c392830057fc2f1e5617b3e4d2995`. All five fixed-reference hashes matched. No living suffix hash or append-only restriction was imposed; the suffix was not read. Neither protected reference tree was written to and no command was executed inside either tree.

## Final repository state

| Item | Final result |
| --- | --- |
| Branch | `maintenance/adjacent-box` |
| HEAD | `dbeaf12ec4b9ea21edd35af4c630466b9eb60022` |
| Immutable archived release blobs | All 3,424 freshly retrieved and identical |
| Existing working release files | 3,423 identical to v3; sole prior approved source substitution retained |
| Approved working theorem-source hash | `82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac` |
| Existing inspector hash | `3d2764d40986f1c3190a4f78fb7968d933d827bf7596269269ec275700557e11`, unchanged this run |
| Existing comparison-driver hash | `6783e206d14979df1ec7a9884137f2593adea8ab6453416f665bd53c58a83b0b`, unchanged |
| Pre-existing untracked files | All 213 unchanged |
| Index SHA-256 | `eca5cebebf1e892c44b75424e421f74a22ddbdee6edd550fa3d2936029006de5`, unchanged |
| Staged paths | None |
| Origin remote | `https://github.com/lcww1/turmite-lean.git`, unchanged |

All pre-existing mathematical sources, historical reports, logs, manifests, inventories and failed statuses retain their preflight bytes. The working tree retains its prior approved tracked edit to `TurmiteLean/Phase3/GammaReturnBoxExamples.lean`, together with existing and newly generated untracked maintenance material. It is not reported as clean; no commit was authorised. Exact path lists are in `path_inventory.json`.

| Annotated archival tag | Object | Commit target |
| --- | --- | --- |
| `truchet-lean-v1.0-A-C2` | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |
| `truchet-lean-v2.0-D1-D4b` | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |
| `truchet-lean-v3.0-D5a-D5b5b` | `edc6024be8d8cffe23acdc600d034417af9c8522` | `dbeaf12ec4b9ea21edd35af4c630466b9eb60022` |

All three tag objects and targets remain unchanged. Nothing was staged, committed, tagged or pushed. No issue, cleanup, archival preparation or M3 work occurred. Verification is complete; stop for human review.

## Reports and evidence

- `postrelease_adjacent_box_M2_utf8_20261016T172349Z_compatibility.md`: exact UTF-8 diff, interface controls, fresh P1 comparisons and scanner controls.
- `postrelease_adjacent_box_M2_utf8_20261016T172349Z_M2_3_results.md`: full fresh declaration, binder, dependency, foundation and universe results, with exact changed theorem types.
- `postrelease_adjacent_box_M2_utf8_20261016T172349Z_M2_4_verification.md`: complete 59/41 coverage and explicit frozen inventories/reference checks.
- `postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/command_manifest.json`: actual fresh commands, expected/actual exits, raw log paths and SHA-256 values; shared archive coverage is identified explicitly.
- `postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/final_preservation.json`: final immutable-source, historical-evidence, index and tag accounting; 171 command-output hashes rechecked.
- `postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/path_inventory.json`: exact final modified/staged/untracked paths and ignored scratch locations.
- `postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/file_hashes.json`: current-run report/evidence hashes, excluding itself to avoid self-reference.

P2 checkpoint records retain their original time-of-gate `PENDING P3` wording. The new completion record resolves the final overall result as M2 PASS; no earlier checkpoint or historical BLOCKED record was retrospectively edited.
