# Phase III final integrity and readiness record — reconciled proposal

**BLOCKED — a further protected-reference change was detected at the final full-payload preservation gate.** Approved `MECHANISM.md` SHA-256 `f966129c1bcb4917a576b0a7b148a74f314c392830057fc2f1e5617b3e4d2995`; observed `17f395bbd0d968cfd62c598cfc3e1e2d7c2e20837e0e8a866e18f949d1564592`. The approved 18,050-line version is a byte-identical prefix, but 80 further lines (29,935 bytes) were appended as §12gp; the file now has 18,130 lines. This further version is **not approved or adopted**. The final portable mathematical audit passed 41 main + 59 archived commands, but the outer observer exited 1 on reference preservation. No final readiness seal was issued. All 3,411 prior candidate files, 3,404 accepted inputs, 871 archived blobs, seven original BLOCKED documents and 8,321 prior ignored observer files remain unchanged; the other five references and HEAD/index/tags are unchanged. Codex did not write either protected tree. No staging, commit, tag or push occurred. Preparation stops for human review.

**Final result: BLOCKED.** The previously drafted conditional readiness assertion was never issued: the final reference-preservation gate failed. The retained protocol below describes requirements, not a passing release seal.

No `seal_final/verification_summary.json` was issued. This is a BLOCKED integrity record, accompanied by the externally hashed blocked manifest. A future readiness assertion would be valid only with a passing fresh seal and matching externally supplied manifest digest. This convention avoids embedding an audit record's own hash, or an audit of this document, recursively into its input. The final completion response is withheld until those checks have actually passed. The manifest includes this record's exact numeric digest.

## Exact integrity assertions

| Item | Required and checked value |
|---|---|
| Branch | `phase3-D5-attachments-spec` |
| HEAD | `e6121550c13ce1729e5210407831416f4d57f4ba` |
| Index SHA-256 | `918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4` |
| Prior accepted input files | 3,404, byte-identical |
| Archived tracked files | 871, byte-identical to HEAD blobs |
| Prior BLOCKED closure files | Seven, byte-identical |
| Proposed full payload | 3,417 files; 2,546 additions; no tracked edits/deletions |
| New reconciliation files | Six, explicitly allowlisted |
| Phase III inventory | 1,169 named declarations / 801 theorems / 374 generated constants |
| Recursive kernel records | 1,543 Phase III / 3,657 combined / 2,114 non-Phase-III |
| Original archive inventories | 738 signatures / 1,552 records, individually unchanged |
| Approved preflight MECHANISM SHA-256 (now drifted) | `f966129c1bcb4917a576b0a7b148a74f314c392830057fc2f1e5617b3e4d2995` |
| Original prefix SHA-256 | `7c91471e6e0b2bcb9a0f9e2697bdde2bbf5cd9e4e346639ccc294f9845b0ae7c` |
| New input-baseline SHA-256 | `33662e6aa7a2157d3dd03d7538e9a309f0bef0236c71658e3d350b07f391a2b9` |
| New observer SHA-256 | `736ba0cb10dc96974a4c7e500ab0c4a1e73dcbb20e6f8649af5dfbddd3136ae9` |
| Portable auditor SHA-256 | `470a4ca54f48d497d537023a4c17550f128cc5fbe6097406a6df212651655ac1` |

Existing tag identities:

| Tag | Annotated object | Commit target |
|---|---|---|
| `truchet-lean-v1.0-A-C2` | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |
| `truchet-lean-v2.0-D1-D4b` | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |

Proposed v3 tag remained **available, absent, and not created** at the final diagnostic check. Tracked/staged diffs are empty and the index is unchanged. There are expected untracked accepted/proposed additions; the working tree is **not clean** in the sense of having no untracked files. No staging, commit, tag, push, cleanup or history operation is performed.

## Final evidence and self-hash handling

- Warm observer: `.lake/phase3_reference_reconciliation/20261015T215741Z/warm/verification_summary.json`.
- Preliminary full-payload trial: `.lake/phase3_reference_reconciliation/20261015T215741Z/cold_preliminary/verification_summary.json`.
- Final exact full-payload audit: `.lake/phase3_reference_reconciliation/20261015T215741Z/cold_final/verification_summary.json`.
- Final integrity/whitespace seal: `.lake/phase3_reference_reconciliation/20261015T215741Z/seal_final/verification_summary.json`.

The final cold audit must pass **41 main + 59 archived commands**, with exact file-set and SHA-256 equality both before and after auditing. The final seal matches every current payload digest to that passed cold result, checks all **2,546 additions** prospectively for whitespace, checks tracked/staged whitespace, and rechecks all six protected references, original prefix/appendix, 3,411 historical inputs and Git identities immediately before readiness. Every successful command must exit 0 except prospective no-index whitespace checks, which may exit 1 with no diagnostics. Any other result blocks readiness.

The final manifest's own numeric SHA-256 is supplied externally in the completion response and final seal. Every other one of the 3,416 payload files has a numeric digest in the manifest. The seal records all 3,417 numeric digests, including the manifest, and is intentionally an ignored observer output external to the proposed archive. Ignored historical trial/audit records are retained; new warm/cold/seal summaries inventory their output hashes. The mathematical reproduction algorithm is durable in the historical closure log, while the new observer and input baseline are included in this candidate. No external manuscript tree is needed for portable mathematical verification.

## Later operation — requires separate explicit human approval

These are instructions for a later authorised operator, **not commands executed by this preparation task**:

1. Obtain approval of the exact final manifest SHA-256, all 3,417 paths, proposed messages and annotated tag name. Recheck the current approved reference version, all other references, frozen inputs, branch, HEAD, index, both tags, tag availability and exact allowlist. Stop on drift; do not refresh baselines automatically.
2. Stage only the 2,546 explicitly listed addition paths using the individual `git add -- <path>` lines in the new manifest. Do not use broad staging. Recheck that tracked files remain unchanged, staged paths equal the approved additions, and `git diff --cached --check` has no diagnostics.
3. Construct/inspect the staged tree and require its path set and all bytes to match the approved 3,417-file allowlist, including the independently approved manifest digest. An index/tree digest cannot be supplied now because staging is prohibited.
4. Only after that separate approval and all preconditions pass, use the approved commit message and create the annotated `truchet-lean-v3.0-D5a-D5b5b` tag pointing to the new commit. Preserve v1/v2 tags exactly. Do not push.
5. Verify the annotated tag's type/object/commit target and verify the committed tree against the approved allowlist. Audit a new Git-free/cache-free export of the **committed** snapshot with the SHA-pinned portable protocol, including both aggregates, exact types/dependencies/physical controls and all 59 archived checks. Check final Git status; all approved payload files should then be tracked with no leftover unintended files. Post-commit results necessarily remain external to the commit they verify.

The historical versioned verifier's pre-archive HEAD/index requirements must remain intact. Do not weaken it to make a newly created commit pass. Portable mathematical verification on a hash-checked export is the established post-commit route. A fresh reference change or additional whitespace problem is a blocker requiring review, not authorisation to edit a source or historical report.

The [reconciliation note](phase3_reference_reconciliation_2026-10-15.md) records the exact approved one-file exception; the [preparation report](phase3_archive_preparation_reconciled.md) records commands, warning handling and mathematical limits. Human review is the next step. No Phase IV, visualisation or new theorem work is included.

## Current stop

The newly observed `MECHANISM.md` version is unapproved. Do not execute the later-operation instructions or infer release readiness from the mathematical PASS. Final diagnostics and complete blocked-payload hashes are in `.lake/phase3_reference_reconciliation/20261015T215741Z/final_preparation_integrity_BLOCKED.json`. The pre-annotation export remains untouched; these final blocker annotations have not been cold-audited as a passing release.
