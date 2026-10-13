# Phase II archive preparation — authorised release D1–D4b

**STAGE 1 PASS — ARCHIVAL COMMIT AND TAG AUTHORISED CONDITIONALLY**

The user's 2026-10-13 two-stage authorisation resolves the sole blocker by removing exactly the final LF byte from the accepted D4b report. Every release mathematical, integrity and addition-equivalent whitespace gate passes. Actual staged-tree/hash/whitespace checks remain mandatory immediately before committing. This report records the pre-commit release payload; commit/tag hashes and post-commit verification are reported separately to avoid a self-referential committed identity.

## Exact payload and provenance

The regenerated [staging manifest](phase2_archive_staging_manifest.md) identifies **871 files**: **106 inherited unchanged files** and **765 explicit additions**. All formerly proposed 725 paths remain included. New release integrity/provenance and live/cold audit evidence explain the increase from 619 additions. Approximately 10.6 MB of historical evidence, including duplicates, is retained as the user requested. Compiler caches, transient build products, Finder files, Git metadata, temporary copies and both reference trees are excluded. No untracked historical file is discarded.

[The integrity note](phase2_release_integrity_note.md) distinguishes the original accepted report from its release copy. Original bytes are retained reversibly as Base64; original D0–D4b hash inventories and verification evidence remain unchanged. Pre-release archive documents/control records and the pre-exception portable auditor are also retained separately. Historical blocked closure reports describe the prior state and are superseded only for release integrity by this note and the fresh release records.

| D4b report version | Bytes | SHA-256 |
|---|---:|---|
| Original accepted report | 101405 | `7ba3155b2dff042c460b098f002555624c5305edd1e8fd905817583cea19e07f` |
| Corrected release report | 101404 | `656cd5758d8374fcef0b4ae3b6d6c1a1165285af9f5185e639001d24c8969618` |

The byte equality `release == original[:-1]` is checked by the portable auditor. The only historical-document exception is this exact path and these exact hashes. All 516 other accepted files are byte-identical; all 106 A–C2 committed files retain their blobs. Only new closure metadata and the new portable preservation check were updated. No Lean source, mathematical manuscript, archived verification script or frozen theorem/dependency inventory changed.

## Complete release verification

| Fresh run | Aggregate / archive build jobs | Commands | Result |
|---|---:|---:|---|
| [Live](phase2_release_evidence/live/verification_summary.json) | 48 / 35 | 59, all exit 0 | PASS |
| [Cache-free relocated](phase2_release_evidence/relocated_clean/verification_summary.json) | 48 / 35 | 59, all exit 0 | PASS |

Both runs check 466 Phase II named declarations (341 theorems), 2114 combined project kernel records, 562 additional/generated types, all 238 D3 named types / 1830 D3 records, and 18 physical-example groups. Original 738 signatures and 1552 records are byte-identical to frozen C2 outputs. Permitted foundations are only `propext`, `Classical.choice` and `Quot.sound`; source/probe scans and dependency records reject proof placeholders, custom assumptions and forbidden escapes.

The mathematical source, configuration and auditor bytes used in the cold copy are hash-checked against the final live inputs. Final passive documentation/observer records are completed afterward and verified by the exact staged/committed payload checker. The relocation has no original `.git` or `.lake`; it needs no protected research tree. It uses the same installed Lean/compiler and operating system, so no independent-compiler or cross-platform result is claimed.

[The Stage 1 record](phase2_release_evidence/stage1_completion.json), [final whitespace precheck](phase2_release_evidence/final_whitespace_check.json), [exception record](phase2_release_evidence/release_preservation_exception.json) and [detached machine index](phase2_closure_evidence/archive_payload_manifest.json) provide exact provenance. A checker error initially classified Git's normal no-index difference exit 1 as failure; zero whitespace diagnostics were present. The classification was corrected and recorded without any further file correction. Any diagnostic or unexpected exit fails the gate. No whitespace rule is disabled.

## Reproducible committed or extracted archive

Prerequisites: Lean 4.34.1, Lake, POSIX shell, Python 3.9+ standard library, UTF-8. The tested Python runtime is 3.13.12. No Mathlib, pip package, external research tree or copied compiler cache is required.

```sh
lean --version
lake --version
lake build
lake build TurmiteLean.Phase2.All
PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 python3 docs/phase2_closure_evidence/audit_archive.py --root . --out .lake/fresh_release_audit
```

Choose a fresh output directory. Historical writer wrappers are preserved for provenance and are not invoked against frozen files: they regenerate historical inventories or enforce the old working arrangement. The new portable auditor executes their frozen read-only kernel/statement/preservation probes and the complete Phase II checks. It accepts a filesystem root without requiring Git metadata and recognises only the authorised report exception. Child environments remove `LEAN_PATH`, `LEAN_SRC_PATH`, `PYTHONPATH` and `PYTHONHOME`. Lake packages remain empty; historical absolute links are not compile/proof dependencies.

The independent [payload checker](phase2_release_evidence/verify_archive_payload.py) verifies working, staged and committed path sets, all detached hashes, and every inherited blob. Supply the machine index's actual digest separately; it is not embedded in itself. After commit, export the exact commit without Git metadata/cache and run the portable audit again into ignored/new external outputs. These post-commit results cannot be embedded in the commit being checked.

## Reviewed archival messages

The following messages are retained exactly from the reviewed preparation, in separate [commit](phase2_release_evidence/commit_message.txt) and [tag](phase2_release_evidence/tag_message.txt) files.

```text
Archive verified Truchet interval-permutation programme D1–D4b

Extend the preserved A–C2 core with canonical entry/end intervals,
native orbit reconstruction, exact integer cell-support boxes,
physical end/start switches, ordered factorisation and current
interval-orbit compatibility with actual Truchet surgery.

Include milestone specifications, exact inventories, kernel audits,
physical counterexamples, closure reconciliation and portable audit.
Lean 4.34.1 / Std: 466 Phase II named declarations (341 theorems),
2,114 combined dependency records; A–C2 738/1,552 entries preserved.

Scope: finite exchanged sets under explicit eventual return.
Current curve interpretation requires outside-F agreement.
Lost/Born/origin, Gamma/companion attachment, hypergraphs, bins,
current boxes and LLRR dynamics/scaling remain unformalised.
Full audit requires Lake, POSIX shell and Python 3 standard library.
```

```text
Verified Truchet Lean Phase II — D1 through D4b
Provisional release identifier: truchet-lean-v2.0-D1-D4b
Lean 4.34.1 / Std; 48 aggregate build jobs
466 Phase II named declarations, including 341 theorems
2,114 audited project records; only standard Lean foundations
Original A–C2 738 signatures and 1,552 dependencies preserved

Canonical interval permutation, native orbit/curve reconstruction,
exact final integer cell boxes, physical end/start factorisation,
intermediate native orbit surgery and ledgers are verified.
Assume eventual return; current geometry requires outside agreement.
No Lost/Born/origin, hypergraph, bin or LLRR scaling closure claimed.
```

The provisional identifier in the previously reviewed tag message becomes the authorised annotated tag `truchet-lean-v2.0-D1-D4b`. It must point to the newly verified commit. The v1 tag is never changed or recreated.

## Git gates and scope

Before staging: branch `phase2-interval-permutation`; HEAD/v1 target `c47a5eae91281790758b73ae1269d6a3f1386300`; v1 annotated object `42d2726b4febe495af69462284d8ece9ef070c57`; inherited index SHA-256 `6ec57ad2ade62fcdf1964b8b31aab46512ddedd70da3c34aaff88f786fafa79b`. No tracked path differs. The exact explicit staging list contains 765 paths. Verify names, blobs, the whole 871-file tree and `git diff --cached --check` before commit. No force operation, history rewrite, branch change, reset/clean or remote push is authorised. Protected trees remain read-only. D5 has not begun.

The formal boundary remains finite Truchet reconstruction under eventual return and, for intermediate physical geometry, outside-F agreement. Lost/Born/origin, companion attachments, hypergraphs, bins, current boxes and LLRR dynamics/scaling remain unformalised.

**STAGE 1 PASS — READY FOR THE AUTHORISED ARCHIVAL COMMIT AND ANNOTATED TAG**
