# Phase III final readiness and seal record — immutable-prefix version

**PASS — archive preparation ready for human approval**, issued only together with the matching PASS definitive cold result and external final seal. No archival Git action is authorised.

This report and its manifest are finalised **before** the definitive cold audit. The actual post-verification PASS/BLOCKED status, complete numeric payload digest mapping, latest whole-file provenance and audit linkage are recorded externally in `.lake/phase3_immutable_prefix/20261015T222309Z/seal/verification_summary.json`. A PASS assertion is valid only with that matching PASS seal, passed definitive cold result and independently supplied manifest SHA-256. The completion response is withheld until these exist. A failed gate instead requires a BLOCKED record; no conditional draft is a release seal.

## Exact acceptance assertions

| Item | Checked value |
|---|---|
| Approved mathematical prefix | 1,593,339 bytes, SHA-256 `f966129c1bcb4917a576b0a7b148a74f314c392830057fc2f1e5617b3e4d2995` |
| Original prefix | 1,583,471 bytes, SHA-256 `7c91471e6e0b2bcb9a0f9e2697bdde2bbf5cd9e4e346639ccc294f9845b0ae7c` |
| Living whole-file version | Provenance only; append-only growth permitted and logged |
| HEAD / branch | `e6121550c13ce1729e5210407831416f4d57f4ba` / `phase3-D5-attachments-spec` |
| Index SHA-256 | `918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4` |
| Prior candidate preservation | All 3,417 files exact, including both historical BLOCKED attempts |
| Accepted mathematical inputs | All 3,404 exact; all 871 archived blobs exact |
| Candidate | 3,424 files; 2,553 additions; zero tracked modifications/deletions |
| Phase III kernel inventory | 1,169 named / 801 theorems / 374 generated / 1,543 records |
| Combined/earlier records | 3,657 combined; 2,114 non-Phase-III; original 738 signatures / 1,552 records |
| Warm mathematical audit | PASS, 40 main + 59 archived commands |
| Definitive cold mathematical audit | Required PASS, 41 main + 59 archived commands; exact full payload before/after |
| Final seal | Required PASS, 2,553 prospective whitespace checks, exact payload/reference/Git checks |

- `truchet-lean-v1.0-A-C2`: annotated object `42d2726b4febe495af69462284d8ece9ef070c57`, target `c47a5eae91281790758b73ae1269d6a3f1386300`.
- `truchet-lean-v2.0-D1-D4b`: annotated object `36fe0a1c5f4e92e0c307363fcce645b1bf868a97`, target `e6121550c13ce1729e5210407831416f4d57f4ba`.

The proposed v3 tag remains absent. The tracked/staged diffs are empty and the index unchanged. There are expected **2,553 untracked additions**; the working tree is not described as clean. Nothing is staged, committed, tagged or pushed.

## Evidence and exact-byte issuance

- Warm: `.lake/phase3_immutable_prefix/20261015T222309Z/warm/verification_summary.json`.
- Preliminary export: `.lake/phase3_immutable_prefix/20261015T222309Z/cold_preliminary/verification_summary.json`.
- Definitive export: `.lake/phase3_immutable_prefix/20261015T222309Z/cold_definitive/verification_summary.json`.
- Separate seal: `.lake/phase3_immutable_prefix/20261015T222309Z/seal/verification_summary.json`.

The manifest's self-entry alone is `EXTERNAL`. Every other 3,423 file has a numeric SHA-256 in the manifest. The seal computes all 3,424 digests including the manifest, ties them to the definitive cold result, and supplies its own external output inventory. This avoids self-hash cycles without a second payload exception. Any subsequent change to a document, verifier, baseline or manifest invalidates that seal and requires a fresh definitive export and seal. A suffix-only manuscript append does not change the mathematical reference: the final boundary validates the same approved bytes and records the latest provenance snapshot.

The initial whole-file snapshot was `17f395bbd0d968cfd62c598cfc3e1e2d7c2e20837e0e8a866e18f949d1564592`, 1,623,274 bytes / 18,130 lines. That is not the mathematical reference digest. At each boundary the observer uses one immutable buffer for the fixed prefix and all provenance fields; an append-only chain is carried between operations. Other five references and all project payload hashes remain exact.

## Later staging/commit/tag — separate approval required

1. Obtain approval of the exact external manifest digest, all 3,424 paths, messages and proposed annotated tag. Recheck branch/HEAD/index/tags, the approved prefix, five fixed reference hashes, complete payload and tag availability; stop on any unapproved drift. Do not silently refresh a baseline.
2. Only after separate authorisation, run the 2,553 individual `git add -- <explicit-path>` commands in the manifest. Do not use broad staging. Verify staged paths equal exactly the approved additions and `git diff --cached --check` has no diagnostics.
3. Inspect the staged tree: exact full path set and every file digest, including the independently approved manifest digest, must match the approved payload. No staged tree hash is claimed now because staging is prohibited.
4. Use separately approved messages to create the archival commit and annotated tag `truchet-lean-v3.0-D5a-D5b5b`; preserve v1/v2 and do not push. Verify the annotated type/object/target and compare the committed tree to the exact approved allowlist.
5. Audit a fresh Git-free/cache-free export of that **committed** snapshot with the SHA-pinned portable auditor. Verify both aggregates, exact types/generated constants/recursive dependencies/physical controls and the separate 59 archived checks. Then check final Git status. Post-commit results are external to the commit they verify.

The historical versioned verifier intentionally enforces the pre-archive Git state. Do not weaken it to accept a new HEAD. Portable mathematical verification on an independently hash-checked export is the post-commit route. No staging, commit, tag, push, cleanup, manuscript edit, visualisation, dynamical bridge or Phase IV is part of this preparation.
