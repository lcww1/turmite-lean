# Evidence — M2: the north-edge history criterion at the shortest strict gap, kernel-checked

This folder holds the evidence of the milestone that
`docs/m2_north_edge_history_shortest_gap_instruction_verbatim.md` commissions and that
`docs/m2_north_edge_history_shortest_gap_report.md` reports. Two parties worked on it: the orchestrating session
(Claude Fable 5.2), which fixed the statements, wrote the briefs, ran its own checks and wrote this file, and ONE
subagent (Claude Opus 5.5 at max effort), which proved the theorems, wrote the focused driver, ran the runs of
record and wrote the report. Every clock time in this file is GMT on 2026-12-10 unless it carries the date 2026-12-11.
`MANIFEST.sha256` lists every file of the milestone with its digest and size: the files of this folder (except the
manifest itself), the report, the verbatim record, the two modules and the five driver files. This file is short on
purpose: the report carries the account; here is what each part of the folder is, who made it, and what it does and
does not show.

## What the milestone adds

- Two Lean modules in a new directory, each with one public theorem and private helpers, and no definition:
  `TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean`
  (`topRight_cell_even_and_south_history_eq_north_history`, the commission's F1) and
  `TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean`
  (`topRight_cell_visit_iff_north_history_odd_of_gap_three`, the commission's F2). The import
  `TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion` gives both names. Lean's own print of the two
  statements is `focused/plateau_north_edge_history_theorem_statements.txt`.
- Both theorems are CONDITIONAL on their hypotheses. Nothing in this folder shows that a pair of returns with those
  hypotheses exists, nor that either side of F2's equivalence holds at any pair, nor which value either history
  label takes at any pair.
- Open and deferred, in the commission's words:
  "F2 gives a criterion at hypothetical shortest-gap pairs. Forcing odd north-edge history at every such pair (P3),
  proving Visit at all strict gaps (P), and establishing whether such a pair exists remain separate questions." and
  "Leave the general column-count formalisation, base-anchor audit and terminal reachability for later."
- Section 6 of the report supersedes two parts of the paper audit `docs/m2_strict_gap_visit_forcing_audit.md`, as
  the commission asks. That is TEXT with citations of kernel-checked declarations; the audit and its instruction
  record are unchanged. The session wrote eight Lean examples for those corrections in two scratch files
  (`orchestrator_checks/conform_corrections_orch.lean.txt`, six examples, and
  `orchestrator_checks/conform_corrections_more_orch.lean.txt`, two); they are conditional examples, and no theorem
  of the library states what they check.
- A focused driver, `scripts/plateau_north_edge_history/` (five files): four made from the files of the previous
  Lean milestone's driver (`scripts/plateau_all_gap_sharing/`) by replacements, and the fifth, the expected
  statements, printed by Lean; the verbatim record; the report; this folder.
- No file that existed at the baseline commit 0145710d was changed. The comparison of the commit's tree with its
  parent can only be made after the commit; it is the session's check after the commit and is not in this folder.

## Sources and their hashes

| file | lines | bytes | sha256 |
|---|---|---|---|
| `docs/m2_north_edge_history_shortest_gap_instruction_verbatim.md` | 67 | 16,557 | `758c94ecb60be0fc3c9ab29ec48bb3d37bea03367e9bb4f99713f9a81915c03e` |
| `TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean` | 231 | 17,817 | `ab44878d8723b9aed7785dbc9b7fae5da19ced347bd71132e98da795773d74c2` |
| `TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean` | 256 | 20,137 | `705758a9a36db6fd446dc14b26f4502a9de2bae8f1feee93b108a0b28e5db0b6` |
| `scripts/plateau_north_edge_history/KernelAudit.lean` | 82 | 5,502 | `16ae36e2cce9b51afc5c5699d55c1f503876622c53102e95fba50220d0a33dd5` |
| `scripts/plateau_north_edge_history/TheoremStatements.lean` | 8 | 1,093 | `f06254387e6238622885049895754f0b08fb17313a289e9a117be5bee322dc57` |
| `scripts/plateau_north_edge_history/check_outputs.py` | 527 | 29,338 | `b5af60c6ac08e02968284789322f87c37c96cc1c52c53e4546cdaa5880482c12` |
| `scripts/plateau_north_edge_history/expected_theorem_statements.txt` | 85 | 5,713 | `93d7f1f3411c30f83cf740f977646cf7f4a25c05f61570c373f7cb216bb2f20d` |
| `scripts/plateau_north_edge_history/verify_plateau_north_edge_history.sh` | 516 | 35,655 | `25e72ab55cce7139736fcdc372d49a34b708ef4a72e5d0e262c1dfc6eff2d905` |

The two modules were last modified at 23:11:51 (`ColumnHistory.lean`) and 23:12:00 (`GapThreeCriterion.lean`), in the
subagent's Phase 1b (three edits of documentation comments; the proofs are those of its first phase, and the export
of the session's kernel check has the same digest before and after the edits), and the five driver files at 23:25:57
(four of them) and 23:26:52 (the expected statements), in its second phase; the verbatim record at 22:24:58. The
session wrote the digests of the eight files at 23:38:46 and re-hashed the files against them at
2026-12-11 00:05:51, 2026-12-11 00:18:37, 2026-12-11 00:57:08, 2026-12-11 01:21:13, 2026-12-11 01:47:59, 2026-12-11
02:40:53 and 2026-12-11 03:11:12:
unchanged each time (the calls: `orchestrator_checks/my_frozen_rehashes_output.txt`; the outputs of those that wrote
to a file: `orchestrator_checks/frozen_eight_rehash_outputs.txt`).

## Commands and results, in the order of the work

Each item names the party and the files that hold the commands, the statuses and the outputs. The subagent's logs give
its Lean, Lake, verifier and driver commands by form and clock line; its 26 commands that start such a process are
printed in full, as it submitted them, from the session's copy of its record in
`orchestrator_checks/subagent_process_command_lines_output.txt` (their starts and ends:
`orchestrator_checks/subagent_process_commands_output.txt`). The session's own starts of Lean, Lake, the exporter,
nanoda and the comparison of compiled module files are listed in `orchestrator_checks/my_process_commands_output.txt`
(12 calls), and `orchestrator_checks/cross_overlap_output.txt` sets them beside the subagent's working windows, each
from a message of the session to the subagent's last tool call before the next message: none of the 12 calls
intersects a window, a background run being taken to its completion notice. By the session's listing of its own record
(`orchestrator_checks/my_closed_modules_and_writes_output.txt`), no Write or Edit call of the session has a path
inside the repository and no Read call of the session names a closed module; the listing prints the session's Bash
commands that hold a closed module's name, and those that name a new directory together with a word or sign that can
write, for the reader to judge.

1. **Baseline and branch (the session, 22:17:59 to 22:24:58).** Baseline commit, toolchain, status and counts by
   plain git commands; three baseline lists (11,732 tracked files; 10,980 tracked files in 116 evidence and archive
   directories; the author's 1,514 untracked files, whose list is not placed:
   `orchestrator_checks/untracked_list_digest.txt` gives its count and digest); the branch; the verbatim record.
   `orchestrator_checks/check_before_launch_output.txt`. The author's message opens with typed words that ask for a
   push of the previous milestone's branch; the session made that push at 22:18:42 (the reflog of the remote-tracking
   branch reads `update by push` at that time), before this work, so the
   baseline commit is on the remote. Nothing of this milestone was pushed.
2. **The two statements fixed before the brief (the session, 22:22:25 to 22:22:29).** Two propositions under
   `#check`, nothing proved: `orchestrator_checks/targets_fixed.lean.txt`, `targets_fixed_out.txt`.
3. **Proofs (the subagent, Phase 1; launched 22:32:50, hand-back 23:01:24).** The two modules, its explicit builds
   and compiles, its own conformance file and its inventory: `subagent/`. Its record shows its first draft of
   `ColumnHistory.lean` at 22:45:45 and its commands placing the two modules at 22:47:11 and 22:54:03
   (`process/orchestrator_transcript_audits.txt`).
4. **The session's contract examples (23:02:23 to 23:02:37, and again 23:15:58 to 23:16:02).** Written while the
   subagent ran its first phase and elaborated after its hand-back: a pre-check against the fixed statements as
   hypotheses, then the examples against the proved theorems, on the bytes of the first hand-back and again on the
   final bytes. Each of the three runs: exit 0. The pre-check holds eighteen examples and printed nothing; each of the
   two later runs accepted 20 examples (the eighteen, and the two fixed propositions, each closed by its theorem),
   with no error, warning or `sorry` line and with byte-identical outputs.
   `orchestrator_checks/conform_part2.lean.txt`, `conform_orch_precheck.lean.txt`,
   `conform_orch.lean.txt`, `conform_orch_out_on_first_handback_bytes.txt`, `conform_orch_out.txt`,
   `pp_compare_output.txt` (the printed types equal the printed targets).
5. **Documentation edits (the subagent, Phase 1b; message 23:10:36, hand-back 23:14:53).** Three edits of
   documentation comments in the two modules; two of them remove a sentence that a clause of the session's first
   brief had prescribed and that was stronger than its evidence (`process/my_failures.txt`, item 4). Both modules
   rebuilt by the subagent: `subagent/`.
6. **The session's exporter and nanoda check, run twice.** On the bytes of the first hand-back (23:02:53 to
   23:05:35) and, after the documentation edits, on the final bytes (23:16:35 to 23:19:15, the run of record):
   `Checked 3698 declarations with no errors`; the export has the same digest in both runs; the three reviewed
   fixtures and two mutation controls behaved as required. `nanoda/README.md`.
7. **The session's Lean examples for the commission's two corrections (three runs; the outputs of the first two
   are stamped 23:16:03 and 23:16:25, the third ran 23:20:42 to 23:20:44).** The first run ended with exit 1
   through an error in the session's own third example; the second, with five examples, exit 0; the third, with a
   sixth example added, exit 0. `orchestrator_checks/conform_corrections_orch.lean.txt`, the two earlier versions
   and the failed run's output beside it (`process/my_failures.txt`, item 5).
8. **Focused driver, development run and controls (the subagent, Phase 2; message 23:21:06, hand-back 23:36:03).**
   `subagent/`. The session's review: `orchestrator_checks/driver_vs_model_output.txt` (every remaining difference
   from the model read), `controls_table_output.txt` (the subagent's 41 control rows tabulated),
   `my_checker_sample_output.txt` (the session's own 71 tampered cases, 68 as wanted; the three others are limits of
   the model's unchanged code and are described in the report), `source_compare_output.txt` (the two private
   helpers that `ColumnHistory.lean` proves again against their originals in the accepted module, byte by byte).
9. **The eight runs of record and the repository build (the subagent, Phase 3; message 23:42:08, hand-back
   23:53:00).** Each run once, into a fresh destination, started with the background option under `nice -n 19`:

   | run | what | start | end | exit | lines of output | last line | records |
   |---|---|---|---|---|---|---|---|
   | 1 | `scripts/verify_parity.sh` (in the checkout) | 2026-12-10 23:43:49 | 2026-12-10 23:47:33 | 0 | 1,182 | `verify_parity: PASS` | `parity_run/` |
   | 2 | `scripts/plateau_slide_failure/` driver | 2026-12-10 23:48:30 | 2026-12-10 23:48:39 | 0 | 308 | `verify_plateau_slide_failure: PASS` | `focused_f2_f3_run/` |
   | 3 | `scripts/plateau_top_right_cell/` driver | 2026-12-10 23:49:00 | 2026-12-10 23:49:07 | 0 | 200 | `verify_plateau_top_right_cell: PASS` | `focused_top_right_cell_run/` |
   | 4 | `scripts/plateau_lower_row_separation/` driver | 2026-12-10 23:49:32 | 2026-12-10 23:49:39 | 0 | 206 | `verify_plateau_lower_row_separation: PASS` | `focused_lower_row_separation_run/` |
   | 5 | `scripts/plateau_south_support_side/` driver | 2026-12-10 23:49:55 | 2026-12-10 23:50:02 | 0 | 219 | `verify_plateau_south_support_side: PASS` | `focused_south_support_side_run/` |
   | 6 | `scripts/plateau_first_contact_visit_count/` driver | 2026-12-10 23:50:18 | 2026-12-10 23:50:26 | 0 | 263 | `verify_plateau_first_contact_visit_count: PASS` | `focused_first_contact_visit_count_run/` |
   | 7 | `scripts/plateau_all_gap_sharing/` driver | 2026-12-10 23:50:41 | 2026-12-10 23:50:48 | 0 | 223 | `verify_plateau_all_gap_sharing: PASS` | `focused_all_gap_sharing_run/` |
   | 8 | `scripts/plateau_north_edge_history/` driver (new) | 2026-12-10 23:51:04 | 2026-12-10 23:51:11 | 0 | 257 | `verify_plateau_north_edge_history: PASS` | `focused_run/` |
   | build | `lake build` in the repository | 2026-12-10 23:51:30 | 2026-12-10 23:51:30 | 0 | 1 | `Build completed successfully (35 jobs).` | `repository_build_run/` |

   Run 1 ran in a disposable checkout that the session made (`orchestrator_checks/make_checkout_neh.sh.txt`,
   `make_checkout_output.txt`): a local clone at the baseline with the eight new files copied in and a COPY of the
   repository's build directory. In all eight runs and in the build Lake compiled nothing: every Lake job was a
   replay of build products that existed before (`orchestrator_checks/record_run_writes_check_output_*.txt`); the
   fresh compilations in the runs are the scripts' own `lake env lean` calls. The nine command lines as the
   subagent submitted them are listed, from the session's copy of its record, in
   `orchestrator_checks/runs_of_record_commands_output.txt`.
10. **Comparisons with the baseline (the subagent and, separately, the session at 23:54:21).** The fourteen outputs
   of run 1 and the five outputs of each of runs 2 to 7, 44 files, are identical to their blobs at 0145710d under
   `docs/m2_all_gap_visit_criterion_next_lap_sharing_evidence/` (its root, `focused_f2_f3/`,
   `focused_top_right_cell/`, `focused_lower_row_separation/`, `focused_south_support_side/`,
   `focused_first_contact_visit_count/` and `focused/`); the five outputs of run 8 are identical to the development
   run's. The session's comparison is `orchestrator_checks/outputs_identity_check_output.txt`; the subagent's is
   under `subagent/`. The copies in this folder were staged after those comparisons.
11. **After the runs (the session, 23:54:53 to 23:57:03).** The frozen checker run on the run of record's five
   files (`orchestrator_checks/my_checker_run_on_record_output.txt`); signatures, rows and roots of the run of record
   against the session's targets and inventory; the compiled files of the two modules in the repository against
   those of the session's fresh build, constant by constant (10 of 10 and 8 of 8 identical; `nanoda/README.md`).
12. **The report's first version and the subagent's first staging tree (the subagent, Phase 4; message 2026-12-11
    00:07:14, hand-back 2026-12-11 00:55:52).** The session's checks of that version by script
    (`orchestrator_checks/main_text_check_output_v1.txt`, `cite_check_output_v1.txt`,
    `decl_cite_check_output_v1.txt`), its reading of the text against both modules and the cited lines, and its
    findings (`process/briefs/phase5/session_review_of_main_text_v1.txt`); its check of the staging tree
    (`orchestrator_checks/check_subagent_stage_1_output.txt`; the output of the tool's first version, which the
    session had not adapted to this round's folders, is kept beside it: `process/my_failures.txt`, item 11).
13. **Two further Lean examples for the first correction (the session; one run, 2026-12-11 01:06:54 to 01:06:58, exit
    0, no output).** `orchestrator_checks/conform_corrections_more_orch.lean.txt`: a cell outside the visited set with
    a half-edge on the curve of the north side of the prescribed cell, and that curve meeting the mirror line with the
    north side being off the origin curve taken as a hypothesis.
14. **The report's second version, the subagent's reading of the session's texts and its second staging tree (the
    subagent, Phase 5; message 2026-12-11 01:26:20, hand-back 2026-12-11 01:46:51).** The session's checks of the
    second version by script (`orchestrator_checks/main_text_check_output_v2.txt`, `cite_check_output_v2.txt`,
    `decl_cite_check_output_v2.txt`) and its findings (`process/briefs/phase6/session_review_of_main_text_v2.txt`);
    the subagent's 21 findings on the session's four texts and two example files are in its hand-back
    (`process/subagent_handback_phase5.txt`), and the session's decision on each is in
    `process/session_decisions_on_readings.txt`; the session's check of the second staging tree:
    `orchestrator_checks/check_subagent_stage_2_output.txt`.
15. **The session's two example files corrected in their comments and elaborated again (the session; one command,
    2026-12-11 01:52:25 to 01:52:29; each of the two elaborations exit 0, no output).** Three comment passages that
    the subagent's reading found imprecise; by the session's script the text outside the doc comments is unchanged.
    `orchestrator_checks/conform_corrections_orch.lean.txt` and `conform_corrections_more_orch.lean.txt` are the
    corrected files; the versions as first elaborated are `conform_corrections_orch_as_first_elaborated.lean.txt` and
    `conform_corrections_more_orch_as_first_elaborated.lean.txt`.
16. **The report's third version, the subagent's re-reading of the session's changed texts and its third staging tree
    (the subagent, Phase 6; message 2026-12-11 02:12:33, hand-back 2026-12-11 02:39:52).** The session's checks of the
    third version by script (`orchestrator_checks/main_text_check_output_v3.txt`, `cite_check_output_v3.txt`,
    `decl_cite_check_output_v3.txt`) and its findings (`process/briefs/phase7/session_review_of_main_text_v3.txt`); by
    its hand-back (`process/subagent_handback_phase6.txt`) the subagent found its 21 findings resolved and made two
    new ones, both on the commit message, and a remark on one comment sentence; the session's decisions on these are
    in the same review file; the session's check of the third staging tree:
    `orchestrator_checks/check_subagent_stage_3_output.txt`.
17. **One more comment sentence of the session's second example file corrected and the file elaborated again (the
    session; 2026-12-11 02:42:34 to 02:42:37, exit 0, no output).** After the subagent's remark in its sixth
    hand-back; by the session's script the text outside the doc comments is unchanged.
    `orchestrator_checks/conform_corrections_more_orch.lean.txt` is the file after this correction; the file as issued
    with Phase 6, between the two corrections, is
    `orchestrator_checks/conform_corrections_more_orch_as_issued_with_phase6.lean.txt`.
18. **The report's fourth version, the subagent's re-reading of the session's third versions and its fourth staging
    tree (the subagent, Phase 7; message 2026-12-11 02:54:12, hand-back 2026-12-11 03:10:25).** The fourth version is
    the report as placed. The session's checks of it by script (`orchestrator_checks/main_text_check_output.txt`,
    `cite_check_output.txt`, `decl_cite_check_output.txt`); the session read every changed line against the third
    version and has no further finding. By its hand-back (`process/subagent_handback_phase7.txt`) the subagent found
    its findings 22 and 23 and its remark resolved and made three new ones, all minor (24 on this README, 25 and 26 on
    the commit message); the session accepted them, and its decisions are joined in
    `process/session_decisions_on_readings.txt`. The same hand-back names two points of the subagent on its own fourth
    version: an entry of its conduct log made after the text was generated (printed labels of twelve commands that
    named scratch files by bare or relative names), which the report and the placed logs therefore do not hold; and a
    sentence on where the second example file's version between the two corrections lies, which the session made exact
    by placing that version in `orchestrator_checks/` as well. The session's check of the fourth staging tree:
    `orchestrator_checks/check_subagent_stage_4_output.txt`.
19. **Staging and placement (the session).** The session's script `process/stage_neh.py` built the staging tree from
    the session's map, its nanoda evidence and the subagent's fourth staging tree, each file of that tree checked
    against the subagent's manifest, and wrote `MANIFEST.sha256`; the generated inputs were written just before by
    `process/make_final_inputs_neh.sh.txt`, the last recheck of the baseline lists among them. The placement itself is
    two copy commands of the session that overwrite nothing, one for this folder and one for the report. Items 1 to
    19 of this README were written before the staging; item 20 was added after the placement.
20. **The check of the placed tree, and four files changed in place (the subagent, Phase 8; the session).** The
    subagent checked the placed tree and read the session's last texts (message 2026-12-11 03:19:15, hand-back
    2026-12-11 03:25:02). By its hand-back its eight checks passed: its 329 staged files in place and identical, the
    report identical to its fourth version, the manifest's digest, lines and coverage, the shape of this folder, the
    copies of its staging records, the texts of its last two hand-backs (by reading), the frozen digests and the
    state of the repository. It found its findings 24 to 26 resolved and made one new finding, 27, minor, on the
    commit message: the item on the session's second listing said that the listing had first counted "three displays
    of text files" among the possible displays of library files, where the fragments so counted were four, the
    fourth being a display of a new module. The session compared the two outputs of its listing tool line by line
    (before: 2 fragments on a new module, 9 on scratch files, 61 unmarked; after: 3, 9, 3 on text files and 57),
    took the finding, corrected the item, added item 23 to `process/my_failures.txt` and this item, changed the
    last sentence of item 19 and the count of the failures list below, and rewrote `MANIFEST.sha256`. So four files
    of this folder changed between the placement and the commit, each replaced once by a copy command of the
    session, and none was added or removed: this file, `process/commit_message.txt`, `process/my_failures.txt` and
    `MANIFEST.sha256`. By the same hand-back the printed output of one command of the subagent in this phase
    labelled its results with bare file names, against the briefs' rule on labels (its conduct entry 23, logged
    after the placement). The brief, the message and the hand-back of this phase, the session's audit of it, the
    brief of the commit and the texts as first placed are not in this folder. By the session's brief for the commit
    the subagent reads the corrected texts before it stages, and a finding there stops the commit.

## The parts of this folder

- The fourteen files at the top level beside this README and the manifest, and `verify_parity_output.txt`: the
  outputs and the captured output of run 1 (the accepted verifier, unchanged); `parity_run/`: its start and end
  records.
- `focused_f2_f3/`, `focused_top_right_cell/`, `focused_lower_row_separation/`, `focused_south_support_side/`,
  `focused_first_contact_visit_count/`, `focused_all_gap_sharing/`: the five outputs of each inherited focused
  driver's run of record; the folders of the same names with `_run` hold each run's start and end records and
  captured output.
- `focused/` and `focused_run/`: the same for the NEW driver — the focused evidence of the two new theorems.
- `repository_build_run/`: the repository build of record.
- `nanoda/`: the session's exporter and nanoda check, with its own README.
- `subagent/`: the subagent's logs, builds, conformance files, inventories, driver development, controls and its
  files for the runs of record, among them the freshness checks, the comparisons and the summaries (the runs' own
  records are the `_run` folders above); `subagent/phase4/` to `subagent/phase7/` hold its checks and its gathering
  and staging scripts of those phases, and `subagent/report/` the files that show how the report was built.
- `orchestrator_checks/`: the session's check scripts as they ran and their outputs.
- `process/`: the session's clock, its failures list, the briefs as issued (`process/briefs/`), its messages to the
  subagent, the bodies of the subagent's hand-backs, the session's script audits of the subagent's record, the commit
  message as drafted before the commit, the staging tools, and, in `process/subagent_staging/`, byte copies of the
  map, the manifest and the left-out list of the subagent's last staging tree. The folders `process/briefs/phase5/`,
  `process/briefs/phase6/` and `process/briefs/phase7/` hold the input files of those phases as issued, so some files
  lie in this folder twice: the two example files as first elaborated (issued with Phase 5) are also in
  `orchestrator_checks/`, as are the corrected files (the first as issued with Phase 6, the second as issued with
  Phase 7) and the second file as issued with Phase 6, between its two corrections
  (`conform_corrections_more_orch_as_issued_with_phase6.lean.txt`), and each version of the session's texts that a
  phase issued is kept there beside the final one.

## What the checks show, and their limits

- The pinned Lean accepted the two modules in the subagent's builds and in the fresh compilations of run 8; nanoda
  accepted the export of their 18 constants with their dependency closure. Both checks are of the statements as
  fixed. The nanoda check is the session's own: it is independent of Lean's kernel in implementation; it is not
  independent of the session, nor of Lean's elaborator and of the exporter, since the export is written from the
  environment that Lean compiled.
- The 44 inherited outputs are byte-identical to the baseline's. Since run 1 used a copy of the repository's build
  directory, it shows what the verifier's own explicit compilations and audit drivers check, and not a build from
  nothing.
- The focused driver's source scan is lexical and its checker reads Lean's output files; the three cases of the
  session's sample that did not behave as wanted (a public theorem of a target's short name inside a nested
  namespace; a table row that names the other new module for a public target; a second public theorem with a
  target's short name in the other module) are limits of the model's code, unchanged here.
- The two corrections of the report's section 6. Checked in Lean, as scratch examples of the session and under
  their hypotheses: that the label difference is 1 on every half-edge of the base curve of the south side of the
  prescribed cell and that every cell with a side on that curve is in the visited set at the return u; that the
  north and east neighbours cannot both lie outside that visited set; the premise of `connected_iff_of_agree` as a
  statement about tile agreement; for the north neighbour, that its lying outside the visited set excludes the visit
  of F2; the same for any cell outside the visited set that has a half-edge connected to the north side of the
  prescribed cell along a curve of the tiling; and the same from that curve meeting the mirror line, with the north
  side being off the origin curve at u taken as a HYPOTHESIS. NOT checked in Lean by either party: that the north
  side is off the origin curve at u (a step of the audit's paper argument, its line 85); that the north side of the
  prescribed cell is paired with its east side in the tile, and so that a half-edge of the east neighbour lies on
  the curve of the north side (the audit cites a step that lies inside the proof of the public
  `topRight_cell_south_support_side` and applies a private helper; no public statement of the library states the
  pairing; two of the examples name the east neighbour, for the corner argument and for its coordinates only); and
  whether the remaining necessary conditions are sufficient. The comments of the two example files were corrected in
  three passages after the subagent's reading and in a fourth, of the second file, after its remark on the corrected
  files; statements and proofs are unchanged, and the files were elaborated again after each correction; the versions
  as first elaborated lie beside them (`process/my_failures.txt`, items 12, 17 and 19).
- Inherited proofs. Neither party verified an inherited proof by reading. Both displayed parts of inherited files. The
  session's commands displayed line ranges of inherited library files that hold statements and, in some, proof lines:
  among them lines 84 to 122 of `TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean`, which hold the private
  helpers that the commission names (its lines 89 to 118) with their proofs, lines 120 to 150 of the same file (a
  private helper with its proof), and lines 257 to 345 and 396 to 410 of
  `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean`. Two listings of the session's own record give
  them. `orchestrator_checks/my_inherited_displays_output.txt`, with `my_inherited_displays_structure_output.txt`,
  names 32 ranges in the spellings of a path that the tool reads; two of the 32 name a path that does not exist (typed
  from a guess) and displayed nothing. `orchestrator_checks/my_inherited_displays_supplement_output.txt` prints every
  `sed -n` or `awk` display fragment of the session's commands whose file argument can be a library file: 72 fragments
  in 34 commands, of which 3 are on a new module, 9 on the session's scratch files, 3 on text files outside the
  library and 57, in 24 commands, unmarked: the unmarked ones are those whose file can be an inherited Lean file of
  the library, as far as the argument and the assignment lines printed with it show. Each of the 32 ranges of the
  first listing lies in one of the 57 fragments (a fragment can hold several ranges; checked by script). The session
  did not count the displayed lines. Its figures and this README's first two versions understated these displays
  (`process/my_failures.txt`, items 20 and 22). The session also read both new modules in full; two private helpers of
  `ColumnHistory.lean` are the text of two private helpers of the accepted `SouthSide.lean`, statement and proof
  (`orchestrator_checks/source_compare_output.txt`).
  By the session's listing of the subagent's record (`orchestrator_checks/subagent_inherited_reads_output.txt`), 41
  Read calls of the subagent name 24 inherited library files, 5 of the calls without a line range (`History.lean`,
  `IntervalVisits.lean`, `Symbols.lean`, `VisitFlux.lean` and `VisitFluxHistory.lean` of `TurmiteLean/Parity/`); by
  its steps log it read three further files whole, in parts (`Returns.lean` of `TurmiteLean/Parity/`, `SouthSide.lean`
  of `TurmiteLean/Highways/PlateauSouthSupportSide/` and `VisitCriterion.lean` of
  `TurmiteLean/Highways/PlateauAllGapSharing/`); 31 of its shell commands name such a file, 30 in a `grep` search and
  one in the text of a log entry; by the report's section 9 it read inherited sources, some in full, to write its own
  proofs, not to check them.
  Mechanically, the inherited proofs in the import closure of the new modules were checked anew by the session's
  fresh build of its 196-module snapshot and, as far as the new constants depend on them, by nanoda
  (`nanoda/README.md`). The scripts' own `lake env lean` calls in the runs of record compiled inherited files anew
  as well: 258 `Compiled` lines in run 1 and ten in runs 2 to 7, by the session's count; the session did not sort
  those ten into files inside and outside that closure.
- The independent review that the commission cites. The author pasted its text into the session's chat, without
  typed words, before the commission; the session read it. The subagent did not see it and no brief quotes it; the
  report relies on the commission's own words for what the review holds.
- `#eval` and `#reduce`. The session's searches (`orchestrator_checks/no_eval_check_output.txt` and
  `no_eval_check_before_placement_output.txt`) cover the four new Lean files of the repository, the files ending
  in `.lean` under the scratch folders that the outputs name, and the scripts of those folders. They found no
  such line in a Lean file, except in three scratch inputs of the session's Python text scan, which hold one as a
  test case and were elaborated by nothing. They do not cover the nanoda snapshot and the disposable checkout,
  which hold copies of tracked sources and of the new files. Of the inherited files, the 32 tracked `.lean` files
  under `scripts/`, the drivers' own Lean files among them, hold no such line
  (`orchestrator_checks/scripts_lean_no_eval_output.txt`). Of the library's inherited sources, the files of the
  nanoda snapshot passed that step's test of line beginnings, whose list holds both commands (`nanoda/README.md`,
  step 1, with the test's limits); the accepted verifier in run 1 and the drivers of runs 2 to 7 print source-scan
  lines of their own (`verify_parity_output.txt` and the captured outputs in the `_run` folders), and which tokens
  those scans test the session did not examine. The session made no other search of the inherited library sources.
  By its own account the session ran no `#eval` and no `#reduce` (the Lean files it elaborated lie in the folders
  searched); for the subagent's scans and conduct see the report's section 9.

## Failures and deviations, by party

- The session's own list: `process/my_failures.txt` (23 items, in order). Its design decisions are
  item B2 of `process/briefs/session_figures_phase4.txt` (among them: two modules in a new directory, a new driver
  folder, the disposable checkout as a clone with a copied build directory, the documentation edits and the nanoda
  chain run twice, and the examples for the two corrections as scratch examples).
- The subagent's own logs of its failures and breaches are under `subagent/`; the report's section 9 gives them with
  counts, and the bodies of its hand-backs are `process/subagent_handback_phase*.txt`.
- The session's script audits of the subagent's record, phase by phase: `process/orchestrator_transcript_audits.txt`
  (they read submitted tool inputs only).

## Not in this folder

The export itself (28,212,748 bytes; its digest is in `nanoda/manifests/exports_and_fixtures.sha256`), compiled
module files, the nanoda snapshot, the disposable checkout, the list of the author's untracked files, the
subagent's private folder, the session's two state-check scripts (they hold patterns that match the author's
untracked entries), the copies of the subagent's record, and the tampered control inputs (digest listings stand in
their place).
