# Complete M2.4 verification — 20261016T172349Z

**P3 / M2.4 PASS.** Fresh P1 and full M2.3 passed before M2.4 began. All 59 archived commands and all 41 main-command checks completed successfully under the unchanged verifiers and acceptance criteria.

## Fresh execution coverage

The core driver completed 44 commands, including its predeclared negative controls and the archived audit wrapper. The archived audit completed all 59 inner commands with exit 0. The main-coverage supplement executed 40 additional commands and linked the already completed archived wrapper from this same fresh run as its forty-first entry. This avoids a redundant second 59-command execution while providing exact coverage of all 41 original main-suite command labels. No historical PASS was used as fresh command evidence.

The original historical 41-command manifest is only a read-only execution plan. Its original 41/59 summaries and all other historical evidence remain unchanged. Fresh commands, working directories, expected/actual exits, output paths and SHA-256 values are retained in `gate_summary.json`, `P3_full_41_summary.json`, `archive_phase2_readonly/verification_summary.json` and the consolidated `command_manifest.json`.

| Required verification | Fresh result |
| --- | --- |
| Default and Phase II/III aggregate builds | PASS |
| Main-suite coverage | All 41 checks; 40 direct commands plus same-run archive wrapper |
| Archived independent read-only audit | All 59 commands |
| Phase III source compilation | All 29 modules, including aggregate |
| Original A–C2 signatures | 738; exact frozen statements preserved |
| Original A–C2 dependency records | 1,552; byte-identical frozen output |
| Phase II named signatures | 466; exact frozen statements |
| Phase II additional constant types | 562; exact frozen statements |
| Phase II combined dependency records | 2,114; byte-identical frozen output |
| Phase III named declarations | 1,169; sole previously approved signature exception |
| Phase III all-constant signatures/records | 1,543; generated constants included |
| Combined prefix dependency records | 3,657; byte-identical frozen audit output |
| Original implicit-binder/dependency controls | Fresh M2.3 PASS, all 801 theorems |
| Physical controls | 50 fresh Phase III certificates and 18 archived Phase II example groups |
| Git tracked-diff whitespace check | PASS, exit 0 |

## Intentional working signature and frozen baseline

The frozen v3 inventories were not rewritten. For every preserved main-suite statement probe, the result must match its frozen statement exactly, except `TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box`. That single statement is checked against the independently approved fresh M2.3 signature, whose only binders are explicit `i` and `hi` and whose two STAR positions use the closed positive certificate. Every original dependency-record line remains byte-identical, including that theorem's allowed foundation record.

The separate M2.3 report retains the exact old/new theorem types, proof/type fingerprints and two recursively added certificates. It also records the absence of new original dependants and zero foundation-membership differences or duplicate records. The combined 3,657-record audit retained its exact frozen bytes; order-insensitive inspector/frozen comparisons do not replace this byte check.

## Scanner, assumptions and archived preservation

The historical scanner and archived wrapper were not modified. The archived scanner completed its original scope, including 453 historical/closure Lean probes, nested Phase II sources, top-level archived sources and Lean scripts. The core scan also covered 79 project/maintenance sources. No proof placeholder, forbidden escape or custom project axiom was accepted. The inspector's `.axiomInfo` project rejection guard remains unchanged; only `propext`, `Classical.choice`, `Quot.sound` are permitted foundations.

P1 separately proved that the unchanged scanner accepts the repaired metadata label and still rejects an actual forbidden declaration in an ignored negative fixture. That disposable fixture was never compiled as accepted mathematical source. The three predeclared main negative controls (unknown identifier and two universe controls) returned their required failures; their explicit-universe follow-ups passed.

The archived audit rechecked its 517 preserved inputs after commands, recognising only its already documented historical D4b-report final-newline release exception. No historical report or evidence was regenerated or edited. The package manifest remains dependency-free; no Mathlib or new package was introduced.

## Protected references

Only the approved first 1,593,339 bytes of `vant-hunts/MECHANISM.md` were read and hashed. SHA-256 is `f966129c1bcb4917a576b0a7b148a74f314c392830057fc2f1e5617b3e4d2995`. The evolving suffix was neither read nor hashed and no append-only condition was applied. All five fixed references matched their frozen hashes:

| Fixed reference | SHA-256 |
| --- | --- |
| `/Users/liamwelsh/Claude/vant-hunts/THEOREM.md` | `2ea5f1b421e0ea4f992c4d86cecab90de7caa1fe8f5f19267ba806089b47365d` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee3_blind_derivation_2026-10-11.md` | `78c92fd2df6914af80406323420c8a87e948b8637faa1bca0397da607f090db2` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee3_report_2026-10-11.md` | `9e94a7767bb2a1df218fe03af463b6052f60b375b01fa27a05f148efc2cb791c` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_blind_derivation_2026-10-11.md` | `5c55985b1c62daf79366754d40be992275382c39285e950f9afd8db07a300995` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_report_2026-10-11.md` | `108cc453e578e690330b3fde145866814c2123d8c05c062f4696616795ac2c13` |

No command was executed inside either protected reference tree, and no reference file was written. Exact prefix/fixed-file results are retained in `P3_reference_preservation.json`. Final repository-wide file, index, tag and path accounting is recorded separately in the final preservation report and inventory.

## Completion boundary

Every fresh required mathematical gate passed. New reports and the corrected harness are also checked for trailing whitespace during final delivery accounting, separately from the completed Git tracked-diff check. No source or verification criterion was changed beyond the fresh P1 copy's explicit UTF-8 return decoding. All original failed attempts remain unchanged and BLOCKED. Stop for human review after final preservation accounting; no staging, commit, tag, push, issue, cleanup or M3 work is authorised or performed.
