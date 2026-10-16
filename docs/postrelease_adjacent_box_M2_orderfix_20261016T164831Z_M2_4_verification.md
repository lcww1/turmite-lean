# M2.4 verification — 20261016T164831Z

**M2.4 BLOCKED; execution started only after fresh M2.3 PASS. Overall M2 BLOCKED.** Verification stopped at the first unexpected failure, at `2026-10-16T16:54:25.649915+00:00`.

| M2.4 step | Result |
| --- | --- |
| Fresh candidate default build | PASS, exit 0 |
| Phase II and Phase III aggregate rebuild | PASS, exit 0 |
| Unmodified archived read-only audit wrapper | FAIL, exit 1; expected 0 |
| Inner archived 59-command suite | Four preliminary commands passed; remaining 55 not executed |
| Additional full 41-command coverage | NOT RUN |
| Explicit archived signature/dependency probes | NOT RUN after scanner failure |
| Final forbidden-token and Git whitespace gates | NOT RUN |
| Final immutable reference prefix and five-file reference checks | NOT RUN |

The four completed inner commands are `lean_version`, `lake_version`, `aggregate_build` and `archived_build`, all exit 0. The audit then rejected a source token before reaching its per-file and kernel inventory probes. Consequently this attempt does not claim a fresh PASS of the 738-signature, 1,552-record or 2,114-record archived audit. Fresh M2.3 independently compared all 3,657 frozen combined-prefix foundation memberships and the full Phase III declaration inventory, as documented in its separate report.

## Exact first failure

The unchanged `docs/phase2_closure_evidence/audit_archive.py` invokes the unchanged `scripts/verify_phase2.py` lexical scanner over nested Lean scripts. The only forbidden-token match in the maintenance inspector is line 48:

```lean
      | .axiomInfo _ => "axiom"
```

The matched word is inside the JSON classification string `"axiom"`; it is not a Lean axiom declaration. The scanner's regular expression does not distinguish strings from source tokens. The inspector remains SHA-256 `05640338ac107cf31bd7df94d4a1d6c102a235a6c57071d5bde30133ddacff65`. Neither inspector nor archived scanner was changed. The literal match and regular expression are preserved in `O2_scanner_failure.json`.

The failed wrapper output is `logs/043_unmodified_archive_phase2_readonly_audit.txt` (SHA-256 `886e8d6519195f2f3567d7b99c54ce8fb73c99a03410f5feb82880cc08c70231`). The inner FAIL summary and all four preliminary logs were copied verbatim into `archive_phase2_readonly_FAILED/`. The original failure summaries remain FAIL/BLOCKED. The core `gate_summary.json` contains no M2.4 PASS gate.

The prepared supplementary runner `run_O2_full_coverage.py` was never invoked. It remains as unexecuted preparation evidence; its required core-PASS precondition is unsatisfied. No later mathematical verification, whitespace gate or reference gate was run after the failure. Subsequent work was limited to failure diagnosis, preservation accounting and new reports.

## Commands and evidence

The main driver recorded 43 commands: 39 ordinary successful exits, three predeclared negative controls with their required exit 1, and one unexpected archive-wrapper exit 1. The 14 isolated O0 cases are separate: three accepts and eleven expected rejections. The four nested archived commands are listed separately, not counted as an additional completed 59-command suite. `command_log.json` consolidates the recorded commands, expected exits where available, output paths and SHA-256 values without changing original logs.

## Preservation after stopping

Read-only provenance accounting confirmed all 3,424 immutable v3 release blobs and 3,423 unchanged original working files, with exactly the existing authorised mathematical-source substitution. All 82 other pre-existing untracked files remain byte-identical; the only changed pre-existing untracked file is the authorised foundation-comparison driver. The original driver bytes are retained separately. Branch, HEAD, index, remote, all three annotated tag objects/targets and historical 41/59 audit summary hashes remain unchanged. This preservation accounting is not a substitute for the uncompleted M2.4 mathematical suite.

No command was executed inside either protected reference tree and no reference file was written. The evolving manuscript suffix was not constrained; the additional immutable-prefix check was not reached in this attempt.

## Review boundary

A further narrow compatibility repair would require review: either change the inspector's classification string while preserving axiom detection, or make the scanner distinguish quoted metadata from actual forbidden declarations. Neither change is authorised by the current foundation-only scope, and neither has been implemented. Stop here for review; do not proceed to M3 or release work.
