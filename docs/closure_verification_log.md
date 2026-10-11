# Closure verification log

2026-10-11. All commands below ran with working directory `/Users/liamwelsh/Claude/turmite-lean`. Reference files were only read; no reference-tree script was executed. No Git mutation was requested or performed. This records kernel acceptance, signature/dependency stability, source review and documentation checks as separate evidence.

## Commands and environment

Exact initial environment and Git command output: [baseline_state.json](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/baseline_state.json). Timestamp format is UTC. The complete command-run metadata is [command_runs.json](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/command_runs.json).

```text
lean --version
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
lake --version
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
```

Each version/Git read exited 0. `lean-toolchain` pins leanprover/lean4:v4.34.1. Lake manifest version 1.2.0 has packages=[], so there is no external dependency version to resolve. The project uses Lean/Std only. The verification script was inspected before execution: it changes to its project root, compiles project sources, regenerates only the current in-project check/signature/audit files, and invokes no reference script. Caller-captured command logs are stored under docs/closure_evidence.

### Initial verification

| Command | Start UTC | Finish UTC | Exit | Complete output |
|---|---|---|---|---|
| `lake build` | 2026-10-11T19:34:51.773929+00:00 | 2026-10-11T19:34:51.927209+00:00 | 0 | [initial_build.txt](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/initial_build.txt) |
| `sh scripts/verify.sh` | 2026-10-11T19:34:51.927535+00:00 | 2026-10-11T19:35:41.426355+00:00 | 0 | [initial_verify.txt](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/initial_verify.txt) |

Both runs succeeded. `lake build` reported 35 jobs. `sh scripts/verify.sh` individually compiled every listed mathematical module, the Basic scaffold and the root import file, checked the inventories and completed the final 35-job build.

### Final post-documentation verification

Both complete post-documentation commands succeeded. The five closure documents and README links were present before these runs. This log was then completed with their outcomes.

| Command | Start UTC | Finish UTC | Exit | Complete output |
|---|---|---|---|---|
| `lake build` | 2026-10-11T19:53:45.813449+00:00 | 2026-10-11T19:53:46.271694+00:00 | 0 | [final_build.txt](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/final_build.txt) |
| `sh scripts/verify.sh` | 2026-10-11T19:53:46.272245+00:00 | 2026-10-11T19:54:37.737368+00:00 | 0 | [final_verify.txt](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/final_verify.txt) |

Final output again reports a successful 35-job build, 738 named signatures, 36 scanned Lean files and 1,552 accepted transitive dependency records. The prior 548 C1 signatures and 1,198 kernel records remain preserved. The four frozen C2 comparisons all pass byte-for-byte; see [final_c2_comparison.json](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/final_c2_comparison.json).

## Inventory and preservation

| Inventory | Count | Meaning |
|---|---:|---|
| Source-text scan | 36 | Root/library/scaffold and verification Lean files selected by the script |
| Named signatures | 738 | Explicitly named library declarations found by the generator, excluding Basic |
| Kernel records | 1,552 | All audited TurmiteLean namespace constants, including generated helpers/constructors |
| C1 signatures preserved | 548 | Existing C1 baseline compared by the preservation script |
| C1 kernel records preserved | 1,198 | Existing C1 baseline compared by the preservation script |

The C2 pre-audit evidence was copied before verification. Frozen C2 files are separate from regenerated current evidence; historical milestone files and docs/verification_log.txt are not rewritten by this closure audit. The current signature generator regenerates scripts/TheoremStatements.lean deterministically. The initial comparison is byte-for-byte, stronger than name/count agreement:

| Frozen C2 evidence | Current file | Byte equality | SHA-256 of both |
|---|---|---|---|
| [c2_theorem_statements.txt](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/c2_theorem_statements.txt) | [theorem_statements.txt](/Users/liamwelsh/Claude/turmite-lean/docs/theorem_statements.txt) | True | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` |
| [c2_kernel_axiom_audit.txt](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/c2_kernel_axiom_audit.txt) | [kernel_axiom_audit.txt](/Users/liamwelsh/Claude/turmite-lean/docs/kernel_axiom_audit.txt) | True | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` |
| [c2_statement_checks.lean.txt](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/c2_statement_checks.lean.txt) | [TheoremStatements.lean](/Users/liamwelsh/Claude/turmite-lean/scripts/TheoremStatements.lean) | True | `558fcb037150ee35a9bebfb34c642dad3526894858684d2e83168a508d1c5656` |
| [c2_verification_log.txt](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/c2_verification_log.txt) | [verification_log.txt](/Users/liamwelsh/Claude/turmite-lean/docs/verification_log.txt) | True | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` |

The “C2” snapshot here is the complete C2 output present at audit start. The older files named milestone_C2_baseline_* are the C1-before-C2 baseline used by the existing preservation script. Both are retained without rewriting. The current four files above remained byte-identical in the initial run; the final comparison confirms the same byte equality after the last run.

## Proof placeholders and transitive dependencies

The source scan rejects sorry, admit, axiom, native_decide, unsafe and implemented_by tokens in all 36 selected Lean files, including comments. The stronger audit enumerates transitive dependencies of all 1,552 project constants and allows only propext, Classical.choice and Quot.sound. No project-specific axiom, sorryAx or nonstandard dependency was found. This is an audit of elaborated proof dependencies, not a claim that source-text scanning alone proves integrity.

The 24 principal signatures and their corresponding exact transitive foundation records are reproduced in [formal_theorem_catalogue.md](/Users/liamwelsh/Claude/turmite-lean/docs/formal_theorem_catalogue.md). The audit includes the component/orbit-pair bijection, finite-affected termination, actual reconstruction, unaffected preservation, arc/support decomposition, exact boxes, intermediate reconstruction, entry criterion, geometric local surgery, abstract neutral warning and the endpoint/event/order identities.

## Git and working-tree identity

Recorded HEAD: `8b26125b14e9ddb8d099678009fa9178a42a6975`. The initial tree was dirty: README.md and TurmiteLean.lean were tracked modifications; nearly all mathematical source modules, milestone records and scripts were untracked. The initial status was captured after the first frozen-evidence files had been created, and includes those new files. The pre-documentation SHA-256 manifest was captured before these closure files and before README was edited. It is [baseline_manifest.json](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/baseline_manifest.json).

This audit verifies the working tree, not the historical HEAD commit. A future commit/tag/archive must include the verified untracked source additions after review. No claim is made that checking out HEAD alone yields A–C2. Git status, source/history preservation and final allowed-change checks are recorded below.

## Conceptual and citation review

Reviewed A’s exact two-orbit proof and finite-cycle presentation; B1’s finite-old-affected implication, first-return extraction and trace; B2’s independent new quotient, path decomposition and inverse laws; unaffected path preservation; C1’s independent arc decomposition, finite support, exact hull/uniqueness and empty support; C2’s unswitch reduction, finite singleton reachability, entry/exit exclusion, local surgery, full-F affected partition, ledger and separate individual-independence proof. No source defect or desired-conclusion assumption was found in those interfaces.

The manuscript review covers corrected §§12gj–12gn, directly relevant earlier population/box definitions, THEOREM Step 2, THEOREM-ADDENDUM surgery, referee3 blind/report and later referee4 corrections. The old midpoint convention is not treated as authoritative. The exact source register has 49 ranges; source hashes/line counts are in [reference_manifest.json](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/reference_manifest.json). The correspondence inventory has 62 rows. Every theorem link is constructed from a 738-declaration live index [declaration_index.json](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/declaration_index.json); final link, line, range and copied-signature checks are recorded below.

Kernel acceptance checks statements inside the Lean model. The proof-source review checks how those statements are established. The conceptual audit checks the scope of the manuscript interpretation. This is not an independent second formal proof implementation, analytic embedding verification, LLRR simulation replay or empirical lap audit.

## Reproducibility checklist

- Run the pinned Lean/Lake tools in the complete verified working-tree snapshot, not HEAD alone.
- Read AGENTS.md and keep both reference trees strictly read-only.
- Run `lake build` and `sh scripts/verify.sh` from turmite-lean; capture exit codes and full output there.
- Compare regenerated theorem statements, dependency records and statement-check input with the frozen C2 copies; also keep the older C1 baseline for the preservation script.
- Verify all mathematical source/config/script/history hashes against baseline_manifest.json; only README and newly created closure documentation should differ.
- Verify reference hashes before reusing numerical source locations.
- Preserve the limitation labels: eventual return, fixed full F, integer cell boxes, no origin/dynamics/bin/topology/interval bridge.
- Obtain user approval before any commit, tag, branch or manuscript edit.

## Final handoff checks

- The final full source scan and transitive audit passed with only the permitted standard foundations. No changed/missing signature, missing required source or nonstandard kernel dependency was found.
- Every theorem link in the five new documents was checked against the live source declaration index, including its absolute path and one-based line. All 24 copied signatures match the regenerated inventory exactly. All 49 manuscript ranges exist at the documented paths; the source-heading/paraphrase correspondence was reviewed. All eight read-only reference hashes are unchanged.
- The correspondence table contains 62 distinct claim rows, each with source reference, scope/hypotheses, status and boundary. Documentation claims of nonformalisation are based on the source/signature review, not a new formal proof of absence.
- Every pre-audit mathematical source, verification script, configuration, generated signature/dependency file and historical milestone document has its original SHA-256. The only changed pre-existing file is README.md. All new non-build files are under docs/. Build products are confined to the project's .lake tree.

Complete citation results: [citation_check.json](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/citation_check.json). Allowed-change and historical/source preservation results: [change_audit.json](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/change_audit.json). Final Git state: [final_state.json](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/final_state.json). Final non-build file hashes (excluding this manifest itself): [final_working_tree_manifest.json](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence/final_working_tree_manifest.json).

HEAD is unchanged. The final Git status still includes the pre-existing modified root import file and the untracked A–C2 implementation; these are not closure-audit source edits. The verified baseline is the complete working tree represented by the manifest, not a tagged release. No commit, tag, branch, reference patch, new theorem milestone or simulation execution was performed.
