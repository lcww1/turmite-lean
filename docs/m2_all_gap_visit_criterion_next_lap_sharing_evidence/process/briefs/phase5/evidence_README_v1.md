# Evidence — M2: all-gap visit criterion and public next-lap sharing, kernel-checked

This folder holds the evidence of the milestone that
`docs/m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md` commissions and that
`docs/m2_all_gap_visit_criterion_next_lap_sharing_report.md` reports. Two parties worked on it: the orchestrating
session (Claude Fable 5.2), which fixed the statements, wrote the briefs, ran its own checks and wrote this file, and
ONE subagent (Claude Opus 5.5 at max effort), which proved the theorems, wrote the focused driver, ran the runs of
record and wrote the report. Times are GMT on 2026-12-09 unless a date is given.
`MANIFEST.sha256` lists every file of the milestone with its digest and size: the files of this folder (except the
manifest itself), the report, the verbatim record, the two modules and the five driver files. This file is short on
purpose: the report carries the account; here is what each part of the folder is, who made it, and what it does and
does not show.

## What the milestone adds

- Two Lean modules in a new directory, each with one public theorem and private helpers, and no definition:
  `TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean` (`topRight_cell_shares_iff_visit`) and
  `TurmiteLean/Highways/PlateauAllGapSharing/NextLapSharing.lean` (`topRight_cell_shares_of_onGamma_succ`). The
  import `TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing` gives both names. Lean's own print of the two
  statements is `focused/plateau_all_gap_sharing_theorem_statements.txt`.
- Both theorems are CONDITIONAL on their hypotheses. Nothing in this folder shows that a pair of returns with those
  hypotheses exists, nor that either side of the equivalence, or the premise of the implication, holds at any pair.
- A focused driver, `scripts/plateau_all_gap_sharing/` (five files), made from the driver of the previous Lean
  milestone by replacements; the verbatim record; the report; this folder.
- No file that existed at the baseline commit 0a9680af was changed. The comparison of the commit's tree with its
  parent can only be made after the commit; it is the session's check after the commit and is not in this folder.

## Sources and their hashes

| file | lines | bytes | sha256 |
|---|---|---|---|
| `docs/m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md` | 67 | 13,281 | `2a28fb320f321f36458192ac89a617f0e9ed9137caf19166cda6a8986e573ee8` |
| `TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean` | 206 | 15,137 | `283c75cb26af91adf9703ed5a2b5b683f9dc6f278564e3f6dee041aa4edcc0c7` |
| `TurmiteLean/Highways/PlateauAllGapSharing/NextLapSharing.lean` | 227 | 16,632 | `5719caa3bcc4b8ae010013ee03883c5f695f437940a8e92c74a13c804e125e30` |
| `scripts/plateau_all_gap_sharing/KernelAudit.lean` | 82 | 5,471 | `08060059e1a3d088866c2f7f1d65f148c9a4ec638b26f1555bd3dc767849ef3a` |
| `scripts/plateau_all_gap_sharing/TheoremStatements.lean` | 8 | 806 | `ac3382ff82652993d5c2954160f0125cea410fc4cbfaf7ff01c9f674c4354939` |
| `scripts/plateau_all_gap_sharing/check_outputs.py` | 527 | 29,170 | `c35129c8bfe8ea7c50933eb56791b82236a5f30c0befa0d2961c6042da2ffbc0` |
| `scripts/plateau_all_gap_sharing/expected_theorem_statements.txt` | 86 | 5,998 | `78fb17a42457cb4c9268a335662ed198bcafbe8cacc61e069e95a1d37449c9ab` |
| `scripts/plateau_all_gap_sharing/verify_plateau_all_gap_sharing.sh` | 513 | 35,268 | `723401bba4d0a1f920cf698269d4cc67d4e4fc560b82df11b93f3272e00f7834` |

The two modules were last modified at 23:05:53 (`VisitCriterion.lean`) and 23:10:39 (`NextLapSharing.lean`), in the
subagent's first phase, and the five driver files at 23:34:56 (four of them) and 23:35:14 (the expected statements),
in its second; the verbatim record at 22:44:52. The session re-hashed the seven source and driver files against the
digests of its Phase 3 brief at 2026-12-10 00:11:36 and at 2026-12-10 01:25:31: unchanged each time.

## Commands and results, in the order of the work

Each item names the party and the files that hold the commands, the statuses and the outputs.

1. **Baseline and branch (the session, 22:43 to 22:45).** Baseline commit, toolchain, status and counts by plain git
   commands; three baseline lists (11,095 tracked files; 10,354 tracked files in 115 evidence and archive
   directories; the author's 1,514 untracked files, whose list is not placed:
   `orchestrator_checks/untracked_list_digest.txt` gives its count and digest); the branch; the verbatim record.
   `orchestrator_checks/check_before_launch_output.txt`.
2. **The two statements fixed before the brief (the session, 22:45:56 to 22:46:00).** Two propositions under
   `#check`, nothing proved: `orchestrator_checks/targets_fixed.lean.txt`, `targets_fixed_out.txt`. The session's
   contract examples were written and pre-checked against the fixed statements as hypotheses before the subagent was
   launched (22:50:12 to 22:50:16): `orchestrator_checks/conform_part2.lean.txt`, `conform_orch_precheck.lean.txt`.
3. **Proofs (the subagent, Phase 1; launched 22:55:42, hand-back 23:22:11).** The two modules, its explicit builds
   and compiles, its own conformance file and its inventory: `subagent/`. Its record shows the first write of
   `VisitCriterion.lean` at 23:05:07 (`process/orchestrator_transcript_audits.txt`).
4. **The session's conformance run (23:23:45 to 23:24:06).** First run exit 1 through a missing import in the
   session's generator; second run exit 0, 16 examples accepted, no error, warning or `sorry` line:
   `orchestrator_checks/conform_orch.lean.txt`, `conform_orch_out.txt`, the failed first file and its output beside
   them, `pp_compare_output.txt` (the printed types equal the printed targets).
5. **The session's exporter and nanoda check (23:24:37 to 23:27:15), run once.** `Checked 3518 declarations with no
   errors`; the three reviewed fixtures and two mutation controls behaved as required. `nanoda/README.md`.
6. **Focused driver, development run and controls (the subagent, Phase 2; message 23:29:26, hand-back 23:45:21).**
   `subagent/`. The session's review: `orchestrator_checks/driver_vs_model_output.txt` (every remaining difference
   from the model read), `controls_table_output.txt` (the subagent's 44 control rows tabulated),
   `my_checker_sample_output.txt` (the session's own 71 tampered cases, 68 as wanted; the three others are limits of
   the model's unchanged code and are described in the report), `source_compare_output.txt` (the prescribed-cell
   conjunction and the public statement of the second theorem against the accepted private lemma, byte by byte).
7. **The seven runs of record and the repository build (the subagent, Phase 3; message 23:48:25, hand-back
   23:58:44).** Each run once, into a fresh destination, started with the background option under `nice -n 19`:

   | run | what | start | end | exit | lines of output | last line | records |
   |---|---|---|---|---|---|---|---|
   | 1 | `scripts/verify_parity.sh` (in the checkout) | 23:50:18 | 23:53:59 | 0 | 1,182 | `verify_parity: PASS` | `parity_run/` |
   | 2 | `scripts/plateau_slide_failure/` driver | 23:54:54 | 23:55:05 | 0 | 308 | `verify_plateau_slide_failure: PASS` | `focused_f2_f3_run/` |
   | 3 | `scripts/plateau_top_right_cell/` driver | 23:55:25 | 23:55:32 | 0 | 200 | `verify_plateau_top_right_cell: PASS` | `focused_top_right_cell_run/` |
   | 4 | `scripts/plateau_lower_row_separation/` driver | 23:55:42 | 23:55:49 | 0 | 206 | `verify_plateau_lower_row_separation: PASS` | `focused_lower_row_separation_run/` |
   | 5 | `scripts/plateau_south_support_side/` driver | 23:55:59 | 23:56:09 | 0 | 219 | `verify_plateau_south_support_side: PASS` | `focused_south_support_side_run/` |
   | 6 | `scripts/plateau_first_contact_visit_count/` driver | 23:56:20 | 23:56:27 | 0 | 263 | `verify_plateau_first_contact_visit_count: PASS` | `focused_first_contact_visit_count_run/` |
   | 7 | `scripts/plateau_all_gap_sharing/` driver (new) | 23:56:38 | 23:56:46 | 0 | 223 | `verify_plateau_all_gap_sharing: PASS` | `focused_run/` |
   | build | `lake build` in the repository | 23:57:03 | 23:57:03 | 0 | 1 | `Build completed successfully (35 jobs).` | `repository_build_run/` |

   Run 1 ran in a disposable checkout that the session made (`orchestrator_checks/make_checkout_agv.sh.txt`,
   `make_checkout_output.txt`): a local clone at the baseline with the eight new files copied in and a COPY of the
   repository's build directory. In all seven runs and in the build Lake compiled nothing: every Lake job was a
   replay of build products that existed before (`orchestrator_checks/record_run_writes_check_output_*.txt`); the
   fresh compilations in the runs are the scripts' own `lake env lean` calls.
8. **Comparisons with the baseline (the subagent and, separately, the session at 23:59:42).** The fourteen outputs
   of run 1 and the five outputs of each of runs 2 to 6 — 39 files — are identical to their blobs at 0a9680af under
   `docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence/` (its root, `focused_f2_f3/`,
   `focused_top_right_cell/`, `focused_lower_row_separation/`, `focused_south_support_side/` and `focused/`); the
   five outputs of run 7 are identical to the development run's. The session's comparison is
   `orchestrator_checks/outputs_identity_check_output.txt`; the subagent's is under `subagent/`. The copies in this
   folder were staged after those comparisons.
9. **After the runs (the session, 2026-12-10 00:00 to 00:01).** The frozen checker run on the run of record's five
   files (`orchestrator_checks/my_checker_run_on_record_output.txt`); signatures, rows and roots of the run of record
   against the session's targets and inventory; the compiled files of the two modules in the repository against
   those of the session's fresh build, constant by constant (5 of 5 and 9 of 9 identical; `nanoda/README.md`).
10. **The report (the subagent, Phase 4; message 2026-12-10 00:13:15, hand-back 2026-12-10 01:17:20).** The first
    version of the report and the subagent's first staging tree; nothing placed. The session's figures for the
    report, its review of the first version and the addendum to its figures:
    `process/briefs/session_figures_phase4.txt`, `process/briefs/phase5/session_review_of_main_text_v1.txt`,
    `process/briefs/phase5/session_figures_addendum_1.txt`.

## The parts of this folder

- The fourteen files at the top level beside this README and the manifest, and `verify_parity_output.txt`: the
  outputs and the captured output of run 1 (the accepted verifier, unchanged); `parity_run/`: its start and end
  records.
- `focused_f2_f3/`, `focused_top_right_cell/`, `focused_lower_row_separation/`, `focused_south_support_side/`,
  `focused_first_contact_visit_count/`: the five outputs of each inherited focused driver's run of record; the
  folders of the same names with `_run` hold each run's start and end records and captured output.
- `focused/` and `focused_run/`: the same for the NEW driver — the focused evidence of the two new theorems.
- `repository_build_run/`: the repository build of record.
- `nanoda/`: the session's exporter and nanoda check, with its own README.
- `subagent/`: the subagent's logs, builds, conformance files, inventories, driver development, controls and its
  records of the runs of record, and its files of the report phases (`subagent/phase4/` and after).
- `orchestrator_checks/`: the session's check scripts as they ran and their outputs.
- `process/`: the session's clock, its failures list, the briefs as issued (`process/briefs/`), its messages to the
  subagent, the bodies of the subagent's hand-backs, the session's script audits of the subagent's record, the
  commit message as drafted before the commit, and the staging tools.

## What the checks show, and their limits

- The pinned Lean accepted the two modules in the subagent's builds and in the fresh compilations of run 7; nanoda
  accepted the export of their 14 constants with their dependency closure. Both checks are of the statements as
  fixed. The nanoda check is the session's own: it is independent of Lean's kernel in implementation and not
  independent of the session.
- The 39 inherited outputs are byte-identical to the baseline's. Since run 1 used a copy of the repository's build
  directory, it shows what the verifier's own explicit compilations and audit drivers check, and not a build from
  nothing.
- The focused driver's source scan is lexical and its checker reads Lean's output files; the three cases of the
  session's sample that did not behave as wanted (a public theorem of a target's short name inside a nested
  namespace; a table row that names the other new module for a public target; a second public theorem with a
  target's short name in the other module) are limits of the model's code, unchanged here.
- Nobody re-read the proofs of the inherited theorems. The independent review that the commission cites was seen by
  neither party. The session's remark on its example C14 (that its hypothesis cannot hold) is a paper reading, not
  checked in Lean.
- No `#eval` and no `#reduce` was run; the session's searches for such lines are
  `orchestrator_checks/no_eval_check_output.txt` and `no_eval_check_before_placement_output.txt` (three scratch
  inputs of the session's Python text scan hold such a line as a test case and were elaborated by nothing).

## Failures and deviations, by party

- The session's own list: `process/my_failures.txt` (19 items, in order, three of them decisions or
  facts to disclose). Its design decisions are item B2 of `process/briefs/session_figures_phase4.txt`.
- The subagent's own logs of its failures and breaches are under `subagent/`; the report's section 9 gives them with
  counts, and the bodies of its hand-backs are `process/subagent_handback_phase*.txt`.
- The session's script audits of the subagent's record, phase by phase: `process/orchestrator_transcript_audits.txt`
  (they read submitted tool inputs only).

## Not in this folder

The export itself (26,381,781 bytes; its digest is in `nanoda/manifests/exports_and_fixtures.sha256`), compiled
module files, the nanoda snapshot, the disposable checkout, the list of the author's untracked files, the
subagent's private folder, the session's two state-check scripts (they hold patterns that match the author's
untracked entries), the copies of the subagent's record, and the tampered control inputs (digest listings stand in
their place).
