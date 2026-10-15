# Phase III archive preparation — D5a through D5b.5b

**BLOCKED — final protected-reference preservation failed.** `vant-hunts/MECHANISM.md` changed during this closure run: approved SHA-256 `7c91471e6e0b2bcb9a0f9e2697bdde2bbf5cd9e4e346639ccc294f9845b0ae7c`, observed SHA-256 `f966129c1bcb4917a576b0a7b148a74f314c392830057fc2f1e5617b3e4d2995`. Its original 17,975-line prefix remains byte-identical to the approved file; 75 lines were appended (18,050 total), with observed modification time 2026-10-15 21:23:04 UTC. The agent did not write that tree. The other five designated reference hashes, all 3,404 accepted project files, HEAD, index and old tags remain unchanged. Fresh mathematical audits passed, but archival preparation must stop pending human reconciliation of the new whole-file reference version. The new hash is not adopted as an approved baseline. No staging, commit, tag or push is authorised or performed.

**Archive preparation BLOCKED by final reference-hash drift; archival actions NOT AUTHORISED.** This is the proposed payload for human review. Nothing is staged, committed or tagged; no remote is contacted. Source refactoring and Phase IV are excluded.

## 1. Accepted baseline and proposed payload

The last approved completion records reconstruct **3,404 accepted files**: the earlier 2,569-file baseline with exactly its two approved aggregate/wrapper updates, plus 835 accepted D5b.5b additions. All 3,404 remain byte-identical to that accepted state during closure. The historical failed initial S4 gate and passing retry are both retained. No current untracked file is classified as accepted merely because it is untracked.

The [explicit staging manifest](phase3_archive_staging_manifest.md) proposes **3,411 files**: **871 unchanged tracked blobs and 2,540 explicit additions**, with **zero tracked modifications/deletions**. Additions are the accepted 2,533 untracked paths plus exactly seven new closure Markdown documents. There are no new Lean modules, edited historical reports, changed verification scripts or extra non-ignored closure files.

All accepted sources, D5a/D5b specifications/plans/reports, versioned verifiers, actual physical certificates, kernel/type inventories and historical evidence are retained. The 3,404 accepted files total **104,601,455 bytes** before the seven closure reports. Most of this is historical audit output and snapshots, deliberately retained. No cleanup or deduplication is performed.

Exclude `.lake`, compiler caches, ignored calculations, temporary/cold-copy trials, Finder metadata, `.git` and all protected reference paths. The manifest names every path explicitly and provides one explicit-path staging command per proposed addition; it does not select directories, wildcard paths or all untracked files.

## 2. Integrity, digests and whitespace

The allowlist contains numeric SHA-256 for the other 3,410 files. Its own digest is measured after finalisation, recorded in the ignored final BLOCKED observer record and supplied in the completion response, rather than recursively embedded in itself. This is the sole self-digest exclusion; it is not a byte-preservation exception. Every proposed file, including the manifest, receives a calculated digest in the final BLOCKED observer record. The manifest's six sibling-document hashes do not refer back to its digest, avoiding a hash cycle.

The accepted baseline manifest is reconstructed from durable approved completion records. Its current endcap hash file lists four other completion records, not itself; closure validates those entries and anchors that endcap at preflight. No recursive self-hash is falsely claimed. The manifest/archive can be audited without depending on an ignored calculation or an unavailable original source tree.

All 2,533 accepted additions relative to HEAD passed prospective `git diff --no-index --check`, without staging. Final checks cover the seven new documents and tracked/staged whitespace as well. A no-index exit 1 with no diagnostic is a legitimate addition/difference, not a whitespace failure. Any diagnostic or unexpected exit blocks preparation; no historical byte may be trimmed without separate authorisation. **No new formatting exception or correction is needed.** Prior A–C2 and Phase II release-integrity exceptions remain historical and unchanged.

## 3. Mathematical verification and preservation

| Audit | Fresh result | Verified scope |
|---|---|---|
| Current versioned Phase III S4 verifier | PASS, 40 main + 59 archived commands | 1,169 named declarations, 801 theorems, 1,543 Phase III and 3,657 combined records; exact accepted types/dependencies |
| Git-free, cache-free relocated portable audit | PASS, 41 main + 59 archived commands | Same exact mathematical inventories, all 3,404 accepted input hashes; both Phase II/III aggregates explicitly built |
| Prospective addition-equivalent whitespace | PASS | No staging; no frozen-file edits |
| Original archive preservation | PASS | All 871 tracked blobs, 738 original signatures and 1,552 records; all 2,114 non-Phase-III records |

The [verification log](phase3_closure_verification_log.md) contains command/output hashes, exit codes, warnings, source/preservation manifest hashes and the complete portable auditor source. Bulky fresh outputs are ignored. Indispensable fresh summary information and the portable reproduction algorithm are embedded in this new Markdown log; no additional non-ignored evidence file is required. Existing 801 theorem types are printed in the new correspondence and remain backed by unchanged accepted machine inventories. All 374 Phase III generated constants are checked, not only named theorems.

A first new portable trial failed because its protocol built Phase III but not the separately imported Phase II aggregate. All source compiles and hashes passed; its first statement probe reported a missing Phase II `.olean`. Only the new ignored protocol was corrected. A second new copy began with neither `.git` nor `.lake` and passed all checks. Both trial records remain untouched. This is an audit-protocol correction, not a theorem, baseline or whitespace exception.

Only `propext`, `Classical.choice`, `Quot.sound` occur as allowed foundational dependencies. Proof scans reject placeholders and escapes; project axiom declarations are rejected. No external Lake package is present. Standard accepted linter/deprecation warnings are logged, not removed by editing historical files.

## 4. Portable reproduction and eventual committed snapshot

Prerequisites: pinned **Lean 4.34.1** and Lake available via the installed toolchain; POSIX shell; **Python 3.9+** standard library; UTF-8. The actual Python/Lake versions are recorded in the verification log. No Mathlib, pip package, original `.git`, ignored evidence, external manuscript or simulation code is needed for mathematical reproduction.

The current historical versioned verifier intentionally enforces the pre-archive HEAD/index/tag arrangement. It must not be silently weakened to accept a new commit. For the eventual commit or an exported tree, use the portable protocol embedded in the verification log. It preserves the approved historical hash exceptions by reusing the existing read-only Phase II auditor. Its generated probes and logs live only in a fresh `.lake` output directory.

1. Export the explicitly approved commit to a new directory, or copy exactly the allowlisted files. Copy no `.git` or `.lake` and no symlink to an original cache/reference tree.
2. Verify every allowlist digest, with the manifest's external digest supplied independently; require the path set exactly equal to the allowlist.
3. Extract the portable auditor from the marked Python block in the verification log; verify its recorded SHA-256.
4. Run the portable auditor with `--root` the exported tree and `--out` a new location inside that tree's `.lake`. It builds both aggregate modules and the root target, checks all exact types/dependencies and all 59 archived commands. Do not invoke evidence-writing historical wrappers.
5. After eventual commit/tag creation is separately approved, verify annotated tag type/object/target, compare the committed tree with the approved allowlist/digests, repeat the cache-free audit and check final Git status. Post-commit results cannot be embedded into the commit they verify.

The tested cold copy contained the 3,404 accepted proof/evidence files. Its mathematical audit passed. Final addition/synchronization of the seven passive closure reports was not reached because the reference-preservation check failed first; no passing complete-payload synchronization is claimed. The same installed compiler/OS is used; no independent-compiler or cross-platform claim is made.

## 5. Suggested archival messages — proposal only

Proposed annotated tag: **`truchet-lean-v3.0-D5a-D5b5b`**. Availability is checked read-only during preparation; it must later target the new approved archival commit. Existing v1/v2 tags must remain unchanged.

Suggested commit message:

```text
Archive verified Truchet attachment and geometric programme D5a–D5b.5b

Preserve the A–C2 and D1–D4b archives and add Phase III local incidence,
independent routing connectivity, factor-invariant interaction blocks,
conditional Gamma/STAR pieces and companion incidence, physical first-return
compression, exact compressed supporting-cell boxes, universal flanking
bounds and explicit inclusive-diameter/bin threshold criteria.

Include specifications, physical counterexamples, complete historical
verification evidence, closure reconciliation, exact theorem catalogue,
explicit payload manifest and portable cache-free verification protocol.
Lean 4.34.1 / Std: 1,169 Phase III named declarations, 801 theorems,
1,543 Phase III and 3,657 combined kernel dependency records.
Original A–C2 738 signatures / 1,552 records and Phase II 2,114 preserved.

Finite Truchet results assume eventual return. Marking and STAR are explicit;
current geometric interpretation requires outside-F agreement. No LLRR
origin/Born/Lost bridge, Jordan/chord closure or scaling law is claimed.
Full audit requires POSIX shell, Python 3 and the pinned Lean/Lake toolchain.
```

Suggested annotated-tag message:

```text
Verified Truchet Lean Phase III — D5a through D5b.5b
Proposed release: truchet-lean-v3.0-D5a-D5b5b
Lean 4.34.1 / Std; no external packages
1,169 Phase III named declarations, including 801 theorems
1,543 Phase III / 3,657 combined audited kernel records
Only propext, Classical.choice and Quot.sound as foundational dependencies
Original 738 signatures / 1,552 records and Phase II 2,114 preserved

Conditional Gamma/STAR attachment blocks, actual first-positive returns,
exact integer cell-support boxes, local flanking bounds and comparator
threshold criteria verified, including physical C1 and C3 counterexamples.
No LLRR selection, origin/Born/Lost, Jordan or scaling closure claimed.
```

These are recommendations, not previously approved immutable message files. The user must approve the concrete manifest and messages before any staging/commit/tag action.

## 6. Git and review boundary

Branch: `phase3-D5-attachments-spec`. HEAD: `e6121550c13ce1729e5210407831416f4d57f4ba`. Index SHA-256: `918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4`. Tracked/staged diffs remain empty. Both annotated archival objects and targets are unchanged; exact identities are in the log. The only new non-ignored files are the seven requested closure documents.

The manuscript/referee wording changes in [the issues register](phase3_reconciliation_issues.md) require approval and are not applied. They do not authorise a mathematical-source change or create an LLRR scaling theorem. **Stop here for human review. No staging, commit, tag, push, history operation, cleanup or next milestone.**
