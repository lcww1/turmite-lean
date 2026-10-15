# Phase III archive preparation — reconciled candidate

**BLOCKED — a further protected-reference change was detected at the final full-payload preservation gate.** Approved `MECHANISM.md` SHA-256 `f966129c1bcb4917a576b0a7b148a74f314c392830057fc2f1e5617b3e4d2995`; observed `17f395bbd0d968cfd62c598cfc3e1e2d7c2e20837e0e8a866e18f949d1564592`. The approved 18,050-line version is a byte-identical prefix, but 80 further lines (29,935 bytes) were appended as §12gp; the file now has 18,130 lines. This further version is **not approved or adopted**. The final portable mathematical audit passed 41 main + 59 archived commands, but the outer observer exited 1 on reference preservation. No final readiness seal was issued. All 3,411 prior candidate files, 3,404 accepted inputs, 871 archived blobs, seven original BLOCKED documents and 8,321 prior ignored observer files remain unchanged; the other five references and HEAD/index/tags are unchanged. Codex did not write either protected tree. No staging, commit, tag or push occurred. Preparation stops for human review.

**Final result: BLOCKED.** The previously drafted conditional readiness assertion was never issued: the final reference-preservation gate failed. The retained protocol below describes requirements, not a passing release seal.

This new supplement follows the [one-version reference reconciliation](phase3_reference_reconciliation_2026-10-15.md). The seven prior BLOCKED closure documents are immutable evidence of a correctly stopped attempt. Their statements that the new hash was unapproved describe the earlier run; human approval was supplied afterward. They are retained in the new payload and are not retroactively marked PASS.

## Candidate and preservation

The [explicit manifest](phase3_archive_staging_manifest_reconciled.md) recalculates **3,417 files**: **871 unchanged tracked files**, **2,533 accepted additions**, **seven prior BLOCKED closure documents**, and **six new reconciliation files**. There are **2,546 proposed additions**, zero tracked modifications/deletions. All historical evidence, duplicate outputs, failed initial gates and passed retries are retained. No cleanup or deduplication is performed.

The six new paths are:

- `docs/phase3_reference_reconciliation_2026-10-15.md`
- `docs/phase3_archive_preparation_reconciled.md`
- `docs/phase3_archive_staging_manifest_reconciled.md`
- `docs/phase3_archive_readiness_reconciled.md`
- `docs/phase3_reference_reconciliation_evidence/input_baseline.json`
- `scripts/phase3/verify_reference_reconciliation.py`

Every path and digest is in the new manifest. Its own digest is the sole external self-hash exception and is supplied in the final observer record/completion response. No other file is excluded from full-payload hashing. `.git`, `.lake`, caches, ignored trials, Finder metadata and protected reference trees are excluded. The frozen 3,404 accepted files, 871 archived blobs and all seven historical closure documents are byte-identical. The accepted historical A–C2 and Phase II release-integrity exceptions remain unchanged; this task adds no source correction.

## Fresh verification protocol and evidence

All fresh audit outputs use `.lake/phase3_reference_reconciliation/20261015T215741Z/`; warm mathematical logs use `.lake/phase3_D5b5b/reconciled_20261015T215741Z_warm/`. These are ignored observer outputs, not archive payload. The new baseline and observer make the protocol reproducible from the payload; the portable auditor source remains preserved in `docs/phase3_closure_verification_log.md`.

| Check | Result / acceptance condition | Scope |
|---|---|---|
| Frozen Phase III S4 verifier through new narrow observer | PASS, 40 main + 59 archived commands; all exits 0 | All unchanged historical checks, with exactly the user-approved in-memory reference hash substitution |
| Final full-payload relocated audit | Mathematical audit PASS, 41 main + 59 archived commands; outer observer FAIL, exit 1 | The reference changed after approval; final preservation/readiness is BLOCKED |
| Exact named statements | PASS | 1,169 Phase III declarations, including 801 theorems |
| Generated constants and transitive kernel audit | PASS | 374 generated constants, 1,543 Phase III / 3,657 combined records |
| Earlier library | PASS | 738 original signatures / 1,552 original records, 2,114 non-Phase-III records |
| Physical controls | KERNEL_PASS | All accepted S1–S4 certificate statements, including actual C1/C3 controls |
| Prospective whitespace and final preservation | Initial 2,546-addition whitespace PASS; final seal NOT RUN | Final reference preservation failed; no release readiness certificate |

Warm observer summary SHA-256: `2a287acaa57ba88f26e509ab2a791a9c63b103b655bf7120b0eadf2387f4f999`. Frozen-verifier summary SHA-256: `e843b6cd1e074cedbc43d2fe5ad349d8658c4b21f95add25c8ea22a0dc41fd6c`. Archived sub-audit summary SHA-256: `bcd3277dc3273f210fb6fa1b86009cd2b445c905c4cf59bbb1d5ccc296bf8df7`. Historical verifier SHA-256: `ef9d37545ccd7f7f8f4cc7069fbaf81ed2be3f11b7adfb326fc153127456efd4`; historical preservation helper SHA-256: `88b9fe925e092bb1945838b53c9544dd5b0d90927a1a934668309465e635e142`. All exact command arrays, durations, exit codes and output hashes are in those fresh summaries and their output inventories. The warm observer's one-field substitution is documented in its source and the reconciliation note.

A preliminary **full 3,417-file payload** cold audit passed after all six new paths existed: 41 main + 59 archived commands, exit 0, initial Git-free/cache-free export, full path/digest equality before and after. Its observer summary SHA-256 is `3f4f48e055646c13f766f4850db2f157c9e3f3be953882a35bef9ccb4ff46515`; its then-current manifest SHA-256 was `1d71ab91951c5cab532cb58df05766803a4cc75275757d71174d6652ae1cec73`. The report, readiness record and manifest were subsequently finalised to record that result. Therefore that preliminary PASS is not used as a digest certificate for the final document bytes. A second fresh `cold_final` export and `seal_final` check are mandatory for the final candidate. The final observer seals the exact final manifest hash externally; it rejects a payload differing by even one byte from `cold_final`. Both attempts remain retained.

Warm main-command warning counts (literal `warning:` occurrences): `{"compile_CompanionHypergraph": 4, "compile_GammaReturnOrbits": 4, "compile_GammaReturnSupport": 1, "compile_GammaReturnSupportExamples": 4, "compile_GammaSlots": 5, "phase3_build": 18}`. They are accepted Lean linter/deprecation warnings and remain recorded; no source is edited to remove them. The cold auditor records warning counts for every main command; the separate archived sub-audit preserves its command outputs. Warnings do not authorise a bypass of any integrity check. No new mathematical or reference integrity failure occurred in the warm reconciliation audit. Earlier failures (the original closure reference drift, the historical portable missing-Phase-II-aggregate trial, and prior milestone failures) remain historical and preserved. A final cold/seal failure blocks this candidate and must be reported without correction of frozen inputs.

Only `propext`, `Classical.choice` and `Quot.sound` are permitted foundations. Scans cover nested Lean sources, infrastructure and historical generated probes; custom project axioms/opaque proof escapes are rejected by the portable protocol and the kernel inventories. The exact generated types and recursive dependency records are compared individually, not merely counted. No external Lake package or Mathlib is introduced.

## Precise commands and output locations

Run from `/Users/liamwelsh/Claude/turmite-lean`, with Lean 4.34.1/Lake, ordinary Python 3.9+ standard library and POSIX shell. No reference-tree command is executed. The frozen Phase III verifier internally performs `lake build`, module compiles, statement probes, the kernel audit and the separate 59-command read-only Phase I/II audit. The portable auditor explicitly builds both Phase II and Phase III aggregates.

```sh
python3 scripts/phase3/verify_reference_reconciliation.py --mode warm --out .lake/phase3_reference_reconciliation/20261015T215741Z/warm
python3 scripts/phase3/verify_reference_reconciliation.py --mode cold --out .lake/phase3_reference_reconciliation/20261015T215741Z/cold_preliminary
python3 scripts/phase3/verify_reference_reconciliation.py --mode cold --out .lake/phase3_reference_reconciliation/20261015T215741Z/cold_final
python3 scripts/phase3/verify_reference_reconciliation.py --mode seal --out .lake/phase3_reference_reconciliation/20261015T215741Z/seal_final --cold-result .lake/phase3_reference_reconciliation/20261015T215741Z/cold_final
```

Each output path must be fresh; reproduction must use new names. These commands are read-only with respect to the candidate, index, history and external references. Python optimisation is rejected because assertions are integrity checks. The warm mode requires the original pre-archive Git state. Cold/seal modes also enforce that state in the outer observer; mathematical reproduction after a later commit uses the portable auditor directly on an independently allowlisted export, not a weakened historical Git check.

The cold observer copies exactly the manifest path set, hashes every file before any cache exists, asserts absence of `.git` and `.lake`, then extracts the SHA-pinned portable auditor into its new ignored runtime directory. After the 41+59 commands it rehashes the entire relocated payload and the source candidate. Passive Markdown/JSON/Python files are included in these checks even when not imported by Lean.

The seal checks all additions with `git diff --no-index --check -- /dev/null <explicit-path>`. Exit 0 or 1 with **no diagnostics** is accepted; exit 1 alone can mean a normal addition. It also requires tracked/staged `git diff --check` exit 0, empty tracked/staged diffs and unchanged index. Any diagnostic or unexpected exit blocks readiness; no whitespace fix is authorised.

## Scope and later archival boundary

The finite reconstruction, conditional Γ/STAR attachment blocks, independent first return `Ψ = δ ∘ Θ`, curve/support/box reconstruction, universal local flanking bounds and comparator-dependent inclusive bins are the accepted scope. Interaction components need not be single final curves. Attachment/new support need not enlarge a box; strict box growth need not increase diameter; larger diameter need not promote a bin. No LLRR selection/STAR/termination bridge, origin/Born/Lost classification, planar Jordan/chord theorem or scaling law is claimed. Manuscript/referee corrections remain unapplied.

Proposed tag remains **`truchet-lean-v3.0-D5a-D5b5b`**, absent and uncreated; existing v1/v2 annotated objects and targets remain fixed. The suggested commit/tag messages in section 5 of the historical preparation report may be retained as **proposals**, with an added note that one externally appended manuscript version was explicitly reconciled, all historical BLOCKED evidence was preserved, and the final complete payload passed a fresh export audit. The messages and exact manifest still require human approval before any Git mutation. See the [readiness record](phase3_archive_readiness_reconciled.md) for later instructions.

## Final stop and preserved failed attempt

The `cold_final` portable summary reports PASS, SHA-256 `99adbd7970bbf57df3248dcf6c6c38925756cf2abf09440263c779d9c987ff2a`. The failed outer observer summary has SHA-256 `7a9a33ccf774b8f98d2e74d04b4d7b87b21449bc5a4b20c536472c0310a2f0fe`. Its exported manifest was `15db8bd68deb5ac0259219769a4f9d91a9069e0a497d76a81fe5f293cff5b8e2`; that exact 3,417-file export and all audit outputs remain retained. The appended §12gp begins with `## 12gp. The Lean Phase III results against §§12gm–12gn: dictionary, the dynamical bridge, reconciliation with PROPOSED corrections, and what the kernel-verified infrastructure formalises of the simulation findings (version 1; nothing applied to §§12gm–12gn, nothing promoted; recorded 2026-10-15, 23:07 BST)`. Its observed added-byte SHA-256 is `43c2699195e83c6b6552bae2ff32fb8aa28e28871e6bb4c68c5efe974d372005`; this is diagnostic information, not a new approved baseline.

Only the newly authorised reconciliation documents have been annotated with this blocker and their new manifest regenerated. Consequently the current BLOCKED documentary candidate differs from the exported attempt in those passive observer documents. No passing full-payload audit or final seal is claimed for these final blocker annotations. The next attempt requires explicit human review of the further reference version and fresh checks; no verifier or baseline is changed to accept it automatically.
