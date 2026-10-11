# Archival release preparation — truchet-lean-v1.0-A-C2

**ARCHIVE PREPARED — COMMIT AND TAG NOT CREATED**

Prepared 2026-10-11. The complete verified A–C2 working tree and closure record are accounted for in an explicit 105-file proposal. All required integrity/build checks pass, including a relocated cache-free reproduction. The archive is ready for approval as the existing verified programme, with the Python verification prerequisite stated below. No Git staging, commit, branch, tag or configuration change was performed.

## Current Git state and baseline identity

- Branch: `master`. HEAD: `8b26125b14e9ddb8d099678009fa9178a42a6975`.
- Before preparation: 9 tracked files, 2 tracked modifications (README.md and TurmiteLean.lean), 83 untracked programme/documentation/evidence files, and no staged changes.
- The proposed release identifier is `truchet-lean-v1.0-A-C2`; that tag is absent and its Git ref name is valid. No branch is proposed.
- The current HEAD contains only the original nine scaffold/configuration files. It does not contain the full formal programme. The approved future commit must include the 83 existing untracked files, both tracked modifications and the 13 new archive-preparation records.

README.md records the complete scope, theorem interfaces, build instructions and closure links. TurmiteLean.lean replaces the old Basic-only root import with A–C2 imports. Both tracked changes are required and match the final closure working tree. Basic.lean is retained separately because the full verifier explicitly compiles the original scaffold.

The final audited working-tree manifest is [docs/closure_evidence/final_working_tree_manifest.json](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/final_working_tree_manifest.json). Its SHA-256 is `ff81f6bced8caad71507b9c4ac38757e0e255ebbe89d5542026763a2e6ba6330`. All 92 of its recorded file hashes match. The .DS_Store entry is historical machine metadata and intentionally excluded; the manifest itself is retained, so the pre-existing proposed archive comprises 92 files. The pre-closure manifest additionally confirms all 34 root/library Lean source hashes.

Exact read-only inspection commands, timestamps, outputs and versions are preserved in [docs/archive_evidence/inspection.json](/Users/liamwelsh/Claude/turmite-lean/docs/archive_evidence/inspection.json). The final unchanged Git/index state and comprehensive file-selection check are recorded in [docs/archive_evidence/final_review.json](/Users/liamwelsh/Claude/turmite-lean/docs/archive_evidence/final_review.json).

## Proposed contents and preservation

| Group | Files |
|---|---:|
| Other necessary project files | 4 |
| Root imports and project configuration | 5 |
| Lean mathematical source modules | 32 |
| Reproducibility evidence | 34 |
| Closure and archive documentation | 7 |
| Frozen theorem-signature and kernel-dependency inventories | 7 |
| Mathematical specifications and milestone reports | 11 |
| Verification scripts | 5 |

See [docs/archive_staging_manifest.md](/Users/liamwelsh/Claude/turmite-lean/docs/archive_staging_manifest.md) for every repository-relative path, Git status, closure-baseline membership, purpose, inclusion decision and review note. Generated signature/dependency inventories, generated statement-check input, the older C1-before-C2 baseline, all 24 closure evidence files and the timestamped historical logs are retained. Build products, Git metadata, the test copy and .DS_Store are excluded. No reference-tree file is included.

All existing sources, verification scripts, toolchain/configuration, milestone/closure documents and original evidence remain byte-identical to the closure record. Verification only regenerated the current signature/check/audit outputs with exactly identical bytes. The new records extend release provenance without replacing historical manifests or logs.

| Authoritative current inventory | SHA-256 matching frozen C2 |
|---|---|
| [docs/theorem_statements.txt](/Users/liamwelsh/Claude/turmite-lean/docs/theorem_statements.txt) | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` |
| [docs/kernel_axiom_audit.txt](/Users/liamwelsh/Claude/turmite-lean/docs/kernel_axiom_audit.txt) | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` |
| [scripts/TheoremStatements.lean](/Users/liamwelsh/Claude/turmite-lean/scripts/TheoremStatements.lean) | `558fcb037150ee35a9bebfb34c642dad3526894858684d2e83168a508d1c5656` |

All comparisons are byte-for-byte, not merely numerical. The existing preservation script also confirms all 548 C1 signatures and 1,198 dependency records. The transitive audit covers all 1,552 project constants, including generated helpers, and finds only propext, Classical.choice and Quot.sound. The scan finds no prohibited placeholders/custom axioms. Signature count and audited constant count are not counts of independent theorems.

## Build and full verification

Lean: 4.34.1, commit 5045d0056413266e57c625dcd7c365b10e377c52, arm64-apple-darwin24.6.0. Lake: 5.0.0-src+5045d00. Python runtime used by the verification wrappers: 3.13.12. `lean-toolchain` pins leanprover/lean4:v4.34.1; Lake manifest version 1.2.0 lists no external packages. Project metadata version 0.1.0 is unchanged; it does not determine the proposed Git tag.

| Command | Location | Start UTC | Finish UTC | Exit | Complete output |
|---|---|---|---|---|---|
| `lake build` | Original workspace | 2026-10-11T20:12:51.743349+00:00 | 2026-10-11T20:12:52.167065+00:00 | 0 | [docs/archive_evidence/build.txt](/Users/liamwelsh/Claude/turmite-lean/docs/archive_evidence/build.txt) |
| `sh scripts/verify.sh` | Original workspace | 2026-10-11T20:12:52.167620+00:00 | 2026-10-11T20:13:39.767309+00:00 | 0 | [docs/archive_evidence/verify.txt](/Users/liamwelsh/Claude/turmite-lean/docs/archive_evidence/verify.txt) |
| `lake build` | Relocated copy, no original cache/Git | 2026-10-11T20:13:39.814212+00:00 | 2026-10-11T20:14:12.465407+00:00 | 0 | [docs/archive_evidence/reproduction_build.txt](/Users/liamwelsh/Claude/turmite-lean/docs/archive_evidence/reproduction_build.txt) |
| `sh scripts/verify.sh` | Relocated copy, no original cache/Git | 2026-10-11T20:14:12.466294+00:00 | 2026-10-11T20:14:57.649779+00:00 | 0 | [docs/archive_evidence/reproduction_verify.txt](/Users/liamwelsh/Claude/turmite-lean/docs/archive_evidence/reproduction_verify.txt) |

Both locations reproduce 35 build jobs, 738 named signatures, 1,552 kernel records, 36 scanned Lean files, zero nonstandard axioms and zero prohibited proof placeholders. The original workspace retains every closure hash before and after verification. The relocated copy reproduces the exact inventories and source/script/configuration bytes, with LEAN_PATH, LEAN_SRC_PATH, PYTHONPATH and PYTHONHOME removed from the child environment. No reference tree or compiler cache was copied.

The test is a newly materialised file copy under the ignored `.lake/archive-reproduction/` directory, not a Git checkout, branch or new commit. It checks clean compilation from the explicit archived-file set using the same installed toolchain/runtime. No different operating system or independent compiler was tested. Complete command metadata and integrity assertions are in [docs/archive_evidence/command_runs.json](/Users/liamwelsh/Claude/turmite-lean/docs/archive_evidence/command_runs.json) and [docs/archive_evidence/integrity_check.json](/Users/liamwelsh/Claude/turmite-lean/docs/archive_evidence/integrity_check.json).

## Reproducibility assessment

| Finding | Classification | Resolution / minimal correction |
|---|---|---|
| Lean sources import only project modules and Std; Lake packages=[] | No obstacle to compilation | Include all source/configuration files; install the pinned Lean toolchain |
| Full verify.sh invokes python3 for generation, scans and historical comparison | Genuine additional verification prerequisite under a literal Lean/Lake-only condition | Declare POSIX shell and Python 3 standard library in release prerequisites; syntax needs 3.8+, tested runtime 3.13.12. This report supplies that documentation. No pip dependency |
| Generator/comparison paths are derived from each script’s own location; no /Users or reference-tree path in executable scripts | No local-directory obstacle | Relocated build/verifier passed, including exact signatures/dependencies |
| Historical C1 baseline files are read by verify_preserved_milestones.py | Genuine required archive inputs, already included | Retain milestone_C2_baseline_theorem_statements.txt and milestone_C2_baseline_kernel_audit.txt; do not rename or discard |
| Root Basic scaffold is directly compiled by verify.sh although no longer in root imports | Genuine required verification input, already included | Keep TurmiteLean/Basic.lean |
| Closure Markdown/JSON contains absolute workspace/reference paths | Documentation/provenance inconvenience | Preserve historical evidence. Navigate repository-relative manifest paths in a relocated checkout; external references are human audit sources, not compilation inputs |
| Historical manifests include ignored .DS_Store and a self-excluding manifest | Reproducibility interpretation issue, no executable dependency | Apply hashes to approved included paths; retain historical provenance unchanged and do not require the excluded machine file |
| GitHub CI uses checkout@v5 and lean-action@v1; its workflow only invokes its build action | Optional online CI, not a local build/verifier prerequisite | Retain tracked workflow; full-verifier CI and action SHA pins are optional future improvements |
| Lake package version 0.1.0 versus proposed v1.0 tag | Optional release bookkeeping | Preserve audited configuration; tag identifier is separate from Lake project metadata |
| Existing project instructions mention initial Milestone A | Historical documentation inconvenience | Closure and release documents explicitly define completed A–C2 scope; no permission/source instruction was rewritten |
| UTF-8 Lean/Python sources and POSIX shell scripts | Runtime/environment convention | Use a UTF-8 environment. On a platform with another default Python encoding, `PYTHONUTF8=1 sh scripts/verify.sh` is a documented invocation option |

**Answer to the tools-only question:** compilation is reproducible from the archive with the pinned Lean/Lake/Std. Full verification is reproducible from the archive with those tools **plus POSIX shell and Python 3 standard library**. Full verification with literally only Lean/Lake/Std has not been achieved and must not be advertised. There is no undocumented package or reference-repository dependency. If eliminating Python is a mandatory approval condition, that is an outstanding release gate requiring a separately approved change to the verifier; none was authorised or applied in this preservation task.

**PROPOSAL — NOT APPLIED** to the existing README, if a later documentation update is approved:

> The mathematical library uses only Lean 4.34.1 and Std. Full verification additionally requires a POSIX shell and Python 3 (standard library only; scripts require Python 3.8 syntax or later).

No source or verification script should be modified merely to make a release check pass. Any future change would require review and a new integrity/verification record. Removing Python from the full verification workflow is not performed or promised by this task.

## Proposed archival commit message

Exact message file: [docs/archive_evidence/proposed_commit_message.txt](/Users/liamwelsh/Claude/turmite-lean/docs/archive_evidence/proposed_commit_message.txt).

```text
Archive verified Truchet reconstruction programme A–C2

- Formalise finite alternating matching and orbit-pair theory
- Verify geometric segment extraction and re-gluing reconstruction
- Verify exact integer cell-coordinate bounding-box reconstruction
- Verify physical join/split surgery and order-independent totals
- Include milestone specifications, reports and closure reconciliation
- Preserve verified Lean 4.34.1 theorem and dependency baseline

Scope: finite affected curves under explicit termination.
LLRR dynamics, Lost/Born identification and interval/hypergraph
extensions remain outside this formalisation.
```

## Proposed annotated tag

Tag: `truchet-lean-v1.0-A-C2`. Annotation file: [docs/archive_evidence/proposed_tag_message.txt](/Users/liamwelsh/Claude/turmite-lean/docs/archive_evidence/proposed_tag_message.txt).

```text
Initial verified Truchet Lean programme — A through C2
Lean 4.34.1
738 named signatures
1,552 audited kernel dependency records
35 successful Lake build jobs
Verified: finite matching skeleton, geometric reconstruction,
integer cell-coordinate boxes, physical join/split identities
and order independence.
Requires explicit termination of affected old trajectories.
Does not formalise LLRR dynamics or later interval/hypergraph theory.
```

## Exact proposed commit and tag commands — NOT EXECUTED

First execute only the approved explicit staging procedure in [docs/archive_staging_manifest.md](/Users/liamwelsh/Claude/turmite-lean/docs/archive_staging_manifest.md), review the staged path list/diff and verify unchanged hashes. Then, only with explicit approval of this commit and tag, use the following from the same repository:

```sh
set -eu
git diff --cached --check
git diff --cached --stat
git diff --cached --name-only
git commit --file docs/archive_evidence/proposed_commit_message.txt
git tag --annotate truchet-lean-v1.0-A-C2 --file docs/archive_evidence/proposed_tag_message.txt HEAD
```

The tag targets HEAD after the approved commit succeeds; it must not point at the currently incomplete scaffold HEAD. No force option, history rewrite, broad staging command, configuration change or push is proposed. Commit identity/configuration would be resolved by the user’s existing Git setup at the authorised execution stage.

## Remaining review and recommendation

Ready for approval of the exact 105-file archive and the two message files, with the stated Python verification prerequisite. There are no source/inventory/inclusion discrepancies to repair. Approval should explicitly review the original untracked implementation, accepted scope limitations and this runtime qualification. The manuscript reconciliation issues remain unresolved mathematical/documentation boundaries, not archival defects or grounds to enlarge the formal theorem claims.

If strict Lean/Lake-only full verification is required, approve a separate minimal verifier revision before committing/tagging; the existing programme remains fully verified in the documented runtime. Absolute historical links and optional CI/version improvements do not prevent a relocated compilation or full verification with that runtime.

**ARCHIVE PREPARED — COMMIT AND TAG NOT CREATED.** No staging, commit, tag, branch, source/manuscript/simulation edit or reference-tree write was performed. This task ends at these preparation records and waits for explicit release authorisation.
