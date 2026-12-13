# Evidence — M2: last visit to the top-right cell and exclusion of two support arcs, kernel-checked

This folder holds the evidence of the milestone that `docs/m2_last_visit_support_arcs_instruction_verbatim.md`
commissions and that `docs/m2_last_visit_support_arcs_report.md` reports. Two parties worked on it: the
orchestrating session (Claude Fable 5.2), which fixed the statements, wrote the briefs, ran its own checks and wrote
this file, and ONE subagent (Claude Opus 5.5 at max effort), which proved the theorems, wrote the focused driver,
ran the runs of record and wrote the report. The commission arrived on 2026-12-12 at 23:47:24 GMT (the stamp of the
message in the session's record); every clock time in this file is GMT, and a stamp of a record is given truncated
to the second. `MANIFEST.sha256` lists every file of the milestone with its digest and size: the files of this
folder (except the manifest itself), the report, the verbatim record, the two modules and the five driver files.
This file is short on purpose: the report carries the account; here is what each part of the folder is, who made it,
and what it does and does not show.

## What the milestone adds

- Two Lean modules in a new directory, with four public theorems, private helpers and no definition:
  `TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean`
  (`topRight_cell_north_history_eq_natParity_last_pass`, the commission's A; `topRight_cell_last_pass_exchanged`,
  its B; `topRight_cell_side_history_eq_natParity_last_pass`, its C) and
  `TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean` (`not_both_entry_sides_support_of_gap_three`,
  its D). Neither module imports the other, so there are two import paths:
  `TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit` and
  `TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs`. Lean's own print of the four statements is
  `focused/plateau_last_visit_support_arcs_theorem_statements.txt`.
- All four theorems are CONDITIONAL on their hypotheses. Nothing in this folder shows that a pair of returns with
  those hypotheses exists, nor which parity the last visiting lap has at any pair, nor which value a history label
  takes at any pair, nor that a cell with a supporting entry side exists at any pair.
- The two further propositions of the commission's section 3 (the criterion with `k % 2 = 0`, and the mask
  equivalence) are checked as Lean EXAMPLES in conformance files outside the library; no declaration of the library
  states them.
- Open and deferred, in the commission's words: "At each shortest-gap tuple the remaining P3 question is whether
  admissibility forces k even." "Neither the parity formula nor the support exclusion alone settles P3." "Leave the
  full visit-count classification, longer-gap forcing, general column-count formalisation, base-anchor and terminal
  reachability audits for later."
- Section 6 of the report supersedes three wordings of the paper audit
  `docs/m2_p3_north_edge_history_forcing_audit.md` (its lines 68, 86 and 102), as the commission asks. That is TEXT
  with citations; the audit and its instruction record are unchanged.
- A focused driver, `scripts/plateau_last_visit_support_arcs/` (five files): four made from the files of the
  previous Lean milestone's driver (`scripts/plateau_north_edge_history/`) by replacements, and the fifth, the
  expected statements, printed by Lean; the descriptive comment in the shell driver's header and in line 4 of
  `TheoremStatements.lean` was replaced afterwards (item 9 below); the verbatim record; the report; this folder.
- By the session's re-hashes of the worktree's 12,380 tracked files against the list taken before the work (the last
  one before the staging: `orchestrator_checks/tracked_baseline_check_summary.txt`), each of those files had its
  listed content at the time of each re-hash, and each status check of the worktree showed no tracked file modified.
  That is what the re-hashes show; they are not a comparison of trees. The comparison of the commit's tree with its
  parent can only be made after the commit; it is the session's check after the commit and is not in this folder.

## Sources and their hashes

| file | lines | bytes | sha256 |
|---|---|---|---|
| `docs/m2_last_visit_support_arcs_instruction_verbatim.md` | 106 | 21,402 | `040a08db169dc1bedd279c9c85a69e77f383b7fef61654d1dcb02529f3d0a015` |
| `TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean` | 295 | 22,644 | `c049bbe4db88ad0778b0199a0bea2bc3422e2339517ec0d0900db92f9c51436c` |
| `TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean` | 270 | 18,573 | `43a31aaea0f973c5846a90d5dd1991f17ee547a7fe4b6ddd6ede2fe55d9cbe33` |
| `scripts/plateau_last_visit_support_arcs/KernelAudit.lean` | 82 | 5,553 | `4f1e8dc545256177968ed9fcd1206318735f4cc10dda46ed3f7e5611cf0d9f24` |
| `scripts/plateau_last_visit_support_arcs/TheoremStatements.lean` | 12 | 1,854 | `76b1093f03a899694f60a4d5036edeb98799bb2b6a3bda43f895b696c86affa6` |
| `scripts/plateau_last_visit_support_arcs/check_outputs.py` | 527 | 29,610 | `b1b111872a99e8ebf2c87ac89aa40763e6ecec7d279096ae5f4e0bfd95db7807` |
| `scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt` | 142 | 8,990 | `d52aa2322a5bff0b8e2015ad7cce37a1d3f1bf90f768006d120a096a9e34b190` |
| `scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh` | 522 | 36,429 | `9176a8fac85bf2ae429cba384148787ded1fd6af435cb0462bb0134ff1fcc087` |

The table is made from the files as they stood when this README was filled. By file time the record was written on
2026-12-12 23:58:06, `LastVisit.lean` last on 2026-12-13 00:37:38, `SupportArcs.lean` last on 2026-12-13 00:53:52
(the documentation correction of Phase 2), the driver's `KernelAudit.lean` and `check_outputs.py` on 2026-12-13
01:00:29, its expected statements on 2026-12-13 01:01:28, and its `TheoremStatements.lean` and shell driver last on
2026-12-13 01:24:16 (the corrected description comments, Phase 2d). The session recorded the eight digests on
2026-12-13 01:27:37 (`orchestrator_checks/frozen_eight.sha256`) and checked the files against that list at its later
state checks; the last such check before the staging is `orchestrator_checks/frozen_eight_check_before_staging.txt`.

## Commands and results, in the order of the work

Each item names the party and the files that hold the commands, the statuses and the outputs. Times are GMT; those
before midnight are of 2026-12-12, the others of 2026-12-13.

1. **Read-only verification before anything else (the session; 2026-12-12 23:51:05).** The two accepted commits and
   their sole parents, the tracked worktree and index of the original checkout, the toolchain pin, and the private
   baseline by the content-list method (the archived list verified first, then exactly its listed files re-hashed):
   `orchestrator_checks/original_checkout_state_at_start_output.txt`. The same script ran again after the runs of
   record (2026-12-13 01:59:52, `original_checkout_state_after_phase3_output.txt`) and before the commit
   (`original_checkout_state_before_commit_output.txt`); the script is `original_checkout_state_lvs.py`. Each of
   these three files is the script's displayed result without two fields of its last line (see each file's first
   line); the lists that the script writes hold file names and stay outside the repository.
2. **The isolated worktree (the session; ONE command, 2026-12-12 23:51:36).** A linked worktree on the new branch
   `lean/m2-last-visit-two-support-arcs-2026-12-12` at a3d09ee7, in a fresh directory under the prefix that the
   commission authorises. The command added the branch ref and the worktree's registration to the repository's
   shared git directory. The worktree had no build products: the session built the unchanged baseline in it
   (`orchestrator_checks/baseline_build_1.txt`, `lake build`, 2026-12-12 23:52:05 to 23:53:12, exit 0;
   `baseline_build_2_gap_three_closure.txt`, the accepted north-edge module with its imports, 2026-12-12 23:53:22 to
   23:55:34, exit 0) and took the lists of its 12,380 tracked files and of the earlier archive directories with
   their digests (2026-12-12 23:54:30 to 23:54:50; the lists stay outside the repository, the results of the
   re-hashes against them are `orchestrator_checks/tracked_baseline_check_summary.txt`).
3. **The statements fixed before the first brief (the session; 2026-12-12 23:55:54).** Six propositions as `#check`
   lines, elaborated by the pinned Lean against the baseline library, exit 0:
   `orchestrator_checks/targets_fixed.lean.txt` and Lean's print `targets_fixed_out.txt`. Nothing is proved or
   defined there.
4. **The commission recorded verbatim (the session; file time 2026-12-12 23:58:06).** Cut from the session's record
   by script and placed with a header (`process/extract_commission_lvs.py`,
   `process/make_verbatim_header_lvs_v2.py`, `process/verbatim_header_template_v2.md`).
5. **Phase 1: the two modules (the subagent; launched 2026-12-13 00:03:59, hand-back 00:44:17).** Brief:
   `process/briefs/brief_phase1.md`; hand-back: `process/subagent_handback_phase1.txt`; the subagent's files of the
   phase are under `subagent/`.
6. **The session's checks of the first hand-back (2026-12-13).** Its exporter and nanoda chain, development run
   (00:45:17 to 00:50:06; `nanoda/`); its conformance file, written from the fixed targets before the hand-back,
   compiled by the pinned Lean (output written 00:50:18, exit 0, empty standard error:
   `orchestrator_checks/conform_orch.lean.txt`, `conform_orch_out_on_first_handback_bytes.txt`; generator
   `make_conform_orch_lvs.py`); Lean's print of the four fixed propositions for the later comparison
   (`targets_printed.lean.txt`, `targets_printed_out.txt`).
7. **Phase 2: the focused driver, its controls and a documentation correction in `SupportArcs.lean` (the subagent;
   message 00:51:37, hand-back 01:09:52).** Brief: `process/briefs/brief_phase2.md`; hand-back:
   `process/subagent_handback_phase2.txt`.
8. **The session's checks of the second hand-back (2026-12-13).** Its exporter and nanoda chain, THE RUN OF RECORD
   (01:10:39 to 01:15:29; `nanoda/`); the driver against its model after undoing the renames (01:10:40,
   `orchestrator_checks/driver_vs_model_output.txt`); the subagent's controls tabulated against the outcomes the
   brief had fixed (01:11:22, `controls_table_output.txt`; the script's first version parsed no row:
   `controls_table_output_first_version_no_row_parsed.txt`); the driver's expected statements against Lean's print
   of the fixed propositions (01:11:30, `signatures_vs_targets_output.txt`); the rows of the driver's declarations
   table against the session's inventory (01:16:35, `rows_vs_inventory_output_development.txt`); the 49 baseline
   outputs and `verify_parity_output.txt` present as blobs of a3d09ee7 and as files (01:17:37,
   `baseline_paths_check_output.txt`).
9. **Phases 2b, 2c and 2d: two descriptive comments of the driver corrected (the subagent, on wordings of the
   session; messages 01:15:46, 01:20:04 and 01:22:51; hand-backs 01:18:18, 01:21:31 and 01:26:43).** The wording
   that the Phase 2 brief had prescribed for those comments was wrong about D; the session's first two corrected
   wordings were stopped by the subagent's reading before any edit, and the third was applied
   (`process/briefs/phase2b/`, `phase2c/`, `phase2d/`; `process/subagent_handback_phase2b.txt`, `2c`, `2d`). The
   eight files were then frozen (the list of digests is of 2026-12-13 01:27:37).
10. **The session's checks on the frozen files (2026-12-13).** The conformance file compiled again (output written
    01:27:38, exit 0, empty standard error; the output has the sha256 of the first: `conform_orch_out.txt`); the
    disposable checkout for run 1 made by one script run (01:27:45 to 01:27:58: `make_checkout_lvs.sh.txt`,
    `make_checkout_output.txt`); the two helpers that `SupportArcs.lean` proves again compared line by line with the
    baseline's (01:31:31, `reproved_helpers_compare_output.txt`).
11. **Phase 3: the runs of record (the subagent; message 01:29:47, hand-back 01:55:56).** Ten commands, each started
    once, one after the other, in the order of the table; brief: `process/briefs/brief_phase3.md`; hand-back:
    `process/subagent_handback_phase3.txt`. Times in the table are of 2026-12-13, read from each run's own `date -u`
    lines.

   | run | what | start | end | exit | lines of output | last line | records |
   |---|---|---|---|---|---|---|---|
   | 1 | `scripts/verify_parity.sh` (in the checkout) | 2026-12-13 01:31:56 | 2026-12-13 01:40:39 | 0 | 1,267 | `verify_parity: PASS` | `parity_run/` |
   | 2 | `scripts/plateau_slide_failure/` driver | 2026-12-13 01:44:42 | 2026-12-13 01:45:10 | 0 | 308 | `verify_plateau_slide_failure: PASS` | `focused_f2_f3_run/` |
   | 3 | `scripts/plateau_top_right_cell/` driver | 2026-12-13 01:45:43 | 2026-12-13 01:46:03 | 0 | 200 | `verify_plateau_top_right_cell: PASS` | `focused_top_right_cell_run/` |
   | 4 | `scripts/plateau_lower_row_separation/` driver | 2026-12-13 01:46:27 | 2026-12-13 01:46:46 | 0 | 206 | `verify_plateau_lower_row_separation: PASS` | `focused_lower_row_separation_run/` |
   | 5 | `scripts/plateau_south_support_side/` driver | 2026-12-13 01:47:09 | 2026-12-13 01:47:24 | 0 | 219 | `verify_plateau_south_support_side: PASS` | `focused_south_support_side_run/` |
   | 6 | `scripts/plateau_first_contact_visit_count/` driver | 2026-12-13 01:47:47 | 2026-12-13 01:48:06 | 0 | 263 | `verify_plateau_first_contact_visit_count: PASS` | `focused_first_contact_visit_count_run/` |
   | 7 | `scripts/plateau_all_gap_sharing/` driver | 2026-12-13 01:48:29 | 2026-12-13 01:48:45 | 0 | 223 | `verify_plateau_all_gap_sharing: PASS` | `focused_all_gap_sharing_run/` |
   | 8 | `scripts/plateau_north_edge_history/` driver | 2026-12-13 01:49:08 | 2026-12-13 01:49:24 | 0 | 257 | `verify_plateau_north_edge_history: PASS` | `focused_north_edge_history_run/` |
   | 9 | `scripts/plateau_last_visit_support_arcs/` driver (new) | 2026-12-13 01:49:48 | 2026-12-13 01:50:09 | 0 | 228 | `verify_plateau_last_visit_support_arcs: PASS` | `focused_run/` |
   | build | `lake build` in the repository | 2026-12-13 01:50:46 | 2026-12-13 01:50:47 | 0 | 1 | `Build completed successfully (35 jobs).` | `repository_build_run/` |

12. **The session's checks after the runs (2026-12-13).** The 49 standard outputs against the blobs of a3d09ee7
    under `docs/m2_north_edge_history_shortest_gap_evidence/`, the programs that ran against their blobs, and the
    new driver's five outputs against its last development run (01:57:03,
    `orchestrator_checks/outputs_identity_check_output.txt`); what differs between the captured output of run 1 and
    the previous `verify_parity_output.txt`, which the commission leaves out of the fourteen (01:58:38,
    `verifier_output_diff_kinds_output.txt`); the new driver's declarations table against the session's inventory
    (01:58:59, `rows_vs_inventory_output_record.txt`); the ten commands as the subagent submitted them
    (`runs_of_record_commands_output.txt`); what was written during run 1 in the checkout and during Phase 3 in the
    worktree, by modification time (01:59:37, `record_run_writes_check_output_run1_checkout.txt`,
    `record_run_writes_check_output_phase3_worktree.txt`); the re-hash of the 12,380 tracked files of the worktree
    (ended 01:59:43: 12,380 lines, each ending in `: OK`); the original checkout (item 1).
13. **Phase 4: the report's first version and the subagent's staging tree (the subagent; message 02:11:25, hand-back
    03:00:12).** It wrote only under its scratch folder. By the session's audit of its record: 143 tool calls, none
    that writes into the worktree, none with lean or lake as a command word, no git mutation, no network command;
    one message with two Edit calls (a breach of the one-call rule that the subagent logged itself). By its logs,
    the first run of its staging script stopped with status 1 before it copied anything and was run again; and by
    its own audit of its log texts in Phase 5, 13 to 16 of its Phase 4 commands appended log text that names scratch
    files without their absolute paths, where its Phase 4 self-check had counted none. The text had 1,041 lines; the
    staging tree 321 files.
14. **The session's review of the first version (2026-12-13, clock entry 03:08:58).** Its own citation check found
    all 108 tagged quotations in their sources once the 93 commission tags were shifted by 13 lines (the text gave
    lines of the commission where the brief prescribed lines of the record); its declaration-citation check and its
    mechanical text check passed; it read the whole text against the two modules, the audit's lines 64 to 68, 86 and
    102 and the inherited declarations the text cites. Twelve findings went back to the subagent, none on a proof
    description; one corrects a line reference of the two proof sections (line 187 cited where the helper's
    statement is at 186). The staging tree: 318 of 321 files identical to their sources and the three logs prefixes
    of their grown sources; privacy counts 0 in each of six keys.
15. **Phase 5: the report's second version, the subagent's reading of three texts of the session, its final staging
    tree (the subagent; message 03:16:08, hand-back 03:55:14).** Brief: `process/briefs/brief_phase5.md`, with an
    addendum to the session's figures. It wrote only under its scratch folder. By the session's audit of its record:
    81 tool calls (Bash 28, Edit 25, Read 19, Write 8 and the hand-back), no message with more than one call, one
    error-flagged result (a search that the shell refused, 03:22:59), none that writes into the worktree, none with
    lean or lake as a command word, no git mutation, no network command, no Read under the session's review folders.
    By its hand-back: all twelve findings applied; the text built three times, the first two builds replaced (the
    first said that no command of the phase had failed, which was false; the second gave an incomplete account of
    Phases 1, 4 and 5); one compaction of its context (logged 03:37:34), after which it re-read its rules and the
    brief; its remarks on the session's three texts as text (`process/subagent_handback_phase5.txt`). The second
    version has 1,070 lines; the final staging tree 418 files.
16. **The session's checks of the second version and of the final staging tree; the remarks taken (2026-12-13).**
    Its citation check found all 109 tagged quotations in the named lines of their sources (93 of the verbatim
    record, 16 of repository files); its declaration-citation check found the name in the cited line for all 58
    citations (as corrected after the first commit attempt, item 17; its first run had counted 57); its mechanical
    text check passed; the differences between the two versions, with the commission tags set aside, are 22 hunks,
    each read against the twelve findings and the further changes that the fifth hand-back lists. The staging tree:
    415 of 418 files identical to their sources and the three logs prefixes of their grown sources; the manifest
    matches 418 of 418; privacy counts 0 in each of six keys on the tree and on the text. The second version is the
    report as placed. The subagent's remarks on the README, the nanoda README and the commit message were taken,
    with two exceptions that item 32 of `process/my_failures.txt` names; the reading copies are in
    `process/briefs/phase5/` and the texts here are the corrected ones. By the session's script over its last copy
    of the subagent's record, none of the 903 tool calls up to the twelfth hand-back names the original checkout
    (`orchestrator_checks/extra_subagent_record_calls_naming_the_original_checkout_output.txt`). The session's
    privacy counts on the tree that it staged for the first placement (699 files): no path or name of an untracked
    file of the original checkout and no agent id; eight strings shaped like an e-mail address, all of them the two
    addresses of the commit message's standing trailer lines, in four files (`process/commit_message.txt`, its
    template with keys, its reading copy under `process/briefs/phase5/`, and the session's commit check
    `process/verify_commit_lvs.py`, which holds the expected trailers); and one match of the pattern for a
    pasted-content tag, the regular expression in `process/extract_commission_lvs.py` that recognises the tag and
    holds no id. The third read-only check of the original checkout (taken 04:01:31): HEAD, branch, index and
    tracked files as before; the private baseline 1,514 files with the listed content and the same digest;
    additional untracked files, by aggregate count only, 450.
17. **The first placement and the first commit attempt (the session placed; the subagent read and stopped; message
    04:10:05, hand-back 04:19:52).** The session copied its staged evidence folder (04:07:16) and the report
    (04:07:20) into the worktree with two `cp` commands and compared the placed files with the staged ones: 699 of
    699 identical. Its brief, its decisions on the subagent's remarks and the other inputs of the attempt are in
    `process/briefs/commit_attempt_1/`, with this README and the session's failures list as first placed; the commit
    message as first placed is that folder's `commit_message.txt`. By the session's audit of the subagent's record:
    18 tool calls (Bash 5, Read 11, Write 1 and the hand-back), no message with more than one call, no error-flagged
    result, no git mutation, its one Write under its scratch folder. By its hand-back
    (`process/subagent_handback_phase6_commit_attempt_1.txt`): its checks of the state, of the placed tree and of
    the path list passed; its reading found four points in the session's texts, and it stopped before staging, with
    no `git add` and no `git commit`. The four points are item 34 of `process/my_failures.txt`. The session checked
    each against its copy of the subagent's record and its own scripts and corrected the commit message, this README
    (the count of 58 in item 16) and its declaration-citation check. The first version of that check and its output
    on the report's second version are kept
    (`orchestrator_checks/decl_cite_check_lvs_first_version_ascii_names_only.py`,
    `orchestrator_checks/decl_cite_check_output_v2_first_run_ascii_names_only.txt`); the output on the first version
    of the report, `orchestrator_checks/decl_cite_check_output_v1.txt`, is also of the check's first version. The
    session then generated its inputs again and staged again. The subagent's logs grew in the attempt, so that four
    of the logs under `subagent/logs/` are now prefixes of their sources
    (`orchestrator_checks/check_subagent_stage_output.txt`); the session copied those four logs as they stood after
    the sixth hand-back, and the four files that the subagent wrote in the attempt, into
    `process/subagent_files_of_commit_attempt_1/`. The session's privacy counts on the tree that it staged for the
    second placement (720 files) are those of the first, with ten strings shaped like an e-mail address in five
    files: the fifth file is the commit message as first placed.
18. **The second placement and the second commit attempt (the session placed; the subagent read and stopped; message
    04:35:57, hand-back 04:42:33).** The session copied the corrected evidence folder over the first-placed one with
    one `cp -R` (04:33:16) and compared the placed files with the staged ones: 720 of 720 identical; every path of
    the first placement was in the new tree, and 21 paths were new. Its second commit brief and the other inputs of
    the attempt are in `process/briefs/commit_attempt_2/`, with this README, the nanoda README and the session's
    failures list as second placed; the commit message as second placed is that folder's `commit_message.txt`. By
    the session's audit of the subagent's record: 16 tool calls (Bash 3, Read 11, Write 1 and the hand-back), no
    message with more than one call, no error-flagged result, no git mutation, its one Write under its scratch
    folder. By its hand-back (`process/subagent_handback_phase7_commit_attempt_2.txt`): its checks of the state, of
    the placed tree and of the path list passed; its reading found one factual error, in the nanoda README (the
    number of the session's comparisons of the snapshot with the worktree), and it stopped before staging, with no
    `git add` and no `git commit`. That finding, and three sentences of the same kind that the session then found in
    the commit message, are item 36 of `process/my_failures.txt`; the four are reworded. The session copied the
    subagent's four logs as they stood after the seventh hand-back, and the four files that the subagent wrote in
    the attempt, into `process/subagent_files_of_commit_attempt_2/`, generated its inputs again and staged again.
    The session's privacy counts on the tree that it staged for the third placement (740 files) are those of the
    second, with twelve strings shaped like an e-mail address in six files: the sixth file is the commit message as
    second placed.
19. **The third placement and the third commit attempt (the session placed; the subagent read and stopped; message
    04:50:38, hand-back 04:56:58).** The session copied the corrected evidence folder over the second-placed one
    with one `cp -R` (04:48:34) and compared the placed files with the staged ones: 740 of 740 identical; every path
    of the second placement was in the new tree, and 20 paths were new. Its third commit brief and the other inputs
    of the attempt are in `process/briefs/commit_attempt_3/`, with this README, the nanoda README and the session's
    failures list as third placed; the commit message as third placed is that folder's `commit_message.txt`. By the
    session's audit of the subagent's record: 17 tool calls (Bash 3, Read 12, Write 1 and the hand-back), no message
    with more than one call, no error-flagged result, no git mutation, its one Write under its scratch folder. By
    its hand-back (`process/subagent_handback_phase8_commit_attempt_3.txt`): its checks of the state, of the placed
    tree and of the path list passed; its reading found two points, one in item 36 of the session's failures list (a
    list of times that ended before the last generation of the session's inputs, and outputs called kept that are
    not in this folder) and one in the lead of the nanoda README (a sentence on which figures and files are the run
    of record's, contradicted by the same README), and it stopped before staging: nothing was added to the index and
    no commit was made. The two are item 37 of `process/my_failures.txt`; both are reworded. The session copied the
    subagent's four logs as they stood after the eighth hand-back, and the four files that the subagent wrote in the
    attempt, into `process/subagent_files_of_commit_attempt_3/`, generated its inputs again and staged again. The
    session's privacy counts on the tree that it staged for the fourth placement (760 files) are those of the third,
    with fourteen strings shaped like an e-mail address in seven files: the seventh file is the commit message as
    third placed.
20. **The fourth placement and the fourth commit attempt (the session placed; the subagent read and stopped; message
    05:09:04, hand-back 05:16:20).** The session copied the corrected evidence folder over the third-placed one with
    one `cp -R` (05:06:24) and compared the placed files with the staged ones: 760 of 760 identical; every path of
    the third placement was in the new tree, and 20 paths were new. Its fourth commit brief and the other inputs of
    the attempt are in `process/briefs/commit_attempt_4/`, with this README, the nanoda README and the session's
    failures list as fourth placed; the commit message as fourth placed is that folder's `commit_message.txt`. By
    the session's audit of the subagent's record: 16 tool calls (Bash 4, Read 10, Write 1 and the hand-back), no
    message with more than one call, no error-flagged result, no git mutation, its one Write under its scratch
    folder. By its hand-back (`process/subagent_handback_phase9_commit_attempt_4.txt`): its checks of the state, of
    the placed tree and of the path list passed; its reading found three points: a statement of its own eighth
    hand-back that item 37 of the session's failures list repeated and that the ninth corrects (in which attempts it
    had read the lead of the nanoda README), the commit message's division of the files under `process/` by party,
    and this README's entry for `process/` in the section on the parts of this folder; and it stopped before
    staging: nothing was added to the index and no commit was made. The three are item 38 of
    `process/my_failures.txt`; all are corrected. The session copied the subagent's four logs as they stood after
    the ninth hand-back, and the four files that the subagent wrote in the attempt, into
    `process/subagent_files_of_commit_attempt_4/`, generated its inputs again and staged again. The session's
    privacy counts on the tree that it staged for the fifth placement (780 files) are those of the fourth, with
    sixteen strings shaped like an e-mail address in eight files: the eighth file is the commit message as fourth
    placed.
21. **The fifth placement and the fifth commit attempt (the session placed; the subagent read and stopped; message
    05:25:59, hand-back 05:32:51).** The session copied the corrected evidence folder over the fourth-placed one
    with one `cp -R` (05:23:04) and compared the placed files with the staged ones: 780 of 780 identical; every path
    of the fourth placement was in the new tree, and 20 paths were new. Its fifth commit brief and the other inputs
    of the attempt are in `process/briefs/commit_attempt_5/`, with this README, the nanoda README and the session's
    failures list as fifth placed; the commit message as fifth placed is that folder's `commit_message.txt`. By the
    session's audit of the subagent's record: 17 tool calls (Bash 5, Read 10, Write 1 and the hand-back), no message
    with more than one call, no error-flagged result, no git mutation, its one Write under its scratch folder. By
    its hand-back (`process/subagent_handback_phase10_commit_attempt_5.txt`): its checks of the state, of the placed
    tree and of the path list passed; its reading found one point, this README's entry for `subagent/` in the
    section on the parts of this folder, which gave a list of kinds as that folder's contents; and it stopped before
    staging: nothing was added to the index and no commit was made. The point is item 39 of
    `process/my_failures.txt`; the entry is rewritten. The same hand-back corrects the ninth one's list of what the
    subagent had read in the fourth attempt: by the session's copy of its record, its Read calls of that attempt
    take in lines 186 to 295 of this README and no line of the placed failures list. After a compaction of its
    context at 05:35:16 the session made ten Bash calls before it re-read its checklist (item 40 of the same list;
    nothing went to the subagent or into the repository in between). The session copied the subagent's four logs as
    they stood after the tenth hand-back, and the four files that the subagent wrote in the attempt, into
    `process/subagent_files_of_commit_attempt_5/`, generated its inputs again and staged again. The session's
    privacy counts on the tree that it staged for the sixth placement (800 files) are those of the fifth, with
    eighteen strings shaped like an e-mail address in nine files: the ninth file is the commit message as fifth
    placed.
22. **The sixth placement and the sixth commit attempt (the session placed; the subagent read and stopped; message
    05:46:05, hand-back 05:51:57).** The session copied the corrected evidence folder over the fifth-placed one with
    one `cp -R` (05:42:45) and compared the placed files with the staged ones: 800 of 800 identical; every path of
    the fifth placement was in the new tree, and 20 paths were new. Its sixth commit brief and the other inputs of
    the attempt are in `process/briefs/commit_attempt_6/`, with this README, the nanoda README and the session's
    failures list as sixth placed; the commit message as sixth placed is that folder's `commit_message.txt`. By the
    session's audit of the subagent's record: 15 tool calls (Bash 3, Read 10, Write 1 and the hand-back), no message
    with more than one call, no error-flagged result, no git mutation, its one Write under its scratch folder. By
    its hand-back (`process/subagent_handback_phase11_commit_attempt_6.txt`): its checks of the state, of the placed
    tree and of the path list passed; it tested the entries of the section on the parts of this folder against
    listings, the entry for `orchestrator_checks/` excepted; its reading found one point, a count in item 40 of the
    session's failures list that left open whether the session's first call after the compaction was one of the ten;
    and it stopped before staging: nothing was added to the index and no commit was made. The point is item 41 of
    `process/my_failures.txt`; item 40 and the sentence of item 21 above are reworded, and the session rewrote the
    entry for `orchestrator_checks/` from a listing. The session copied the subagent's four logs as they stood after
    the eleventh hand-back, and the four files that the subagent wrote in the attempt, into
    `process/subagent_files_of_commit_attempt_6/`, generated its inputs again and staged again. The session's
    privacy counts on the tree that it staged for the seventh placement (820 files) are those of the sixth, with
    twenty strings shaped like an e-mail address in ten files: the tenth file is the commit message as sixth placed.
23. **The seventh placement and the seventh commit attempt (the session placed; the subagent read and stopped;
    message 05:58:31, hand-back 06:02:43).** The session copied the corrected evidence folder over the sixth-placed
    one with one `cp -R` (05:56:37) and compared the placed files with the staged ones: 820 of 820 identical; every
    path of the sixth placement was in the new tree, and 20 paths were new. Its seventh commit brief and the other
    inputs of the attempt are in `process/briefs/commit_attempt_7/`, with this README, the nanoda README and the
    session's failures list as seventh placed; the commit message as seventh placed is that folder's
    `commit_message.txt`. By the session's audit of the subagent's record: 15 tool calls (Bash 3, Read 10, Write 1
    and the hand-back), no message with more than one call, no error-flagged result, no git mutation, its one Write
    under its scratch folder. By its hand-back (`process/subagent_handback_phase12_commit_attempt_7.txt`): its
    checks of the state, of the placed tree and of the path list passed; it tested each of the eight entries of the
    section on the parts of this folder against a listing; its reading found one point, two words in the commit
    message's item on the sixth commit attempt that had nothing in the item to refer to; and it stopped before
    staging: nothing was added to the index and no commit was made. The point is item 42 of
    `process/my_failures.txt`; that item of the commit message is reworded. The session copied the subagent's four
    logs as they stood after the twelfth hand-back, and the four files that the subagent wrote in the attempt, into
    `process/subagent_files_of_commit_attempt_7/`, generated its inputs again and staged again. The tree staged for
    the eighth placement holds one more file with the two trailer addresses, the commit message as seventh placed;
    the session repeats its privacy counts on that tree before it places it and gives them in its hand-back to the
    author. What follows this README is not in this folder: the copy of the corrected evidence folder over the
    seventh-placed one, the subagent's reading of the corrected texts, its check of the placed tree, the staging and
    the commit by the subagent's two git commands, and the session's check of the commit.

## The parts of this folder

- The fourteen files at the top level beside this README and the manifest, and `verify_parity_output.txt`: the
  outputs and the captured output of run 1 (the accepted verifier, unchanged); `parity_run/`: its start and end
  records.
- `focused_f2_f3/`, `focused_top_right_cell/`, `focused_lower_row_separation/`, `focused_south_support_side/`,
  `focused_first_contact_visit_count/`, `focused_all_gap_sharing/`, `focused_north_edge_history/`: the five outputs
  of each inherited focused driver's run of record; the folders of the same names with `_run` hold each run's start
  and end records and captured output.
- `focused/` and `focused_run/`: the same for the NEW driver — the focused evidence of the four new theorems.
- `repository_build_run/`: the repository build of record.
- `nanoda/`: the session's exporter and nanoda check, with its own README.
- `subagent/` (334 files): files of the subagent's scratch folder, copied by its staging script;
  `process/subagent_staging/stage_map.tsv` names the source of each file that it staged, and
  `process/subagent_staging/left_out.txt` what it left out. The subfolders: `subagent/logs/` (its four logs as they
  stood at that staging); `subagent/phase1/`, `subagent/phase2/`, `subagent/phase2d/`, `subagent/phase4/` and
  `subagent/phase5/` (by the phase of the work); `subagent/controls/`; `subagent/runs_of_record/` (the runs' own
  records are the `_run` folders above). Among these files are its builds, conformance files, inventories, the
  driver's development, its controls, its comparisons and summaries for the runs of record, the two versions of the
  report with their drafts, templates, build scripts, checks and lists of claims, the outputs of its first, stopped
  staging run, its audit of its own log texts and the checks it made for its reading of the session's three texts;
  the list is a selection, not the folder's whole contents.
- `orchestrator_checks/` (89 files, no subfolder), all the session's: its check scripts as they ran (30 Python
  scripts, and three shell scripts kept as `.sh.txt`); three Lean files that it wrote for its checks, kept as
  `.lean.txt`; 51 captured outputs, of those scripts and files, of two baseline builds and of checks that its
  commands made; and two lists, `orchestrator_checks/frozen_eight.sha256` (the digests of the eight frozen files)
  and `orchestrator_checks/lean_files_no_replay.txt` (341 Lean files, none of them a closed module).
- `process/`: the session's clock, its failures list, its messages to the subagent, the bodies of the subagent's
  hand-backs, the session's script audits of the subagent's record and the commit message as drafted before the
  commit. In `process/briefs/`: the briefs as issued, one draft that was not sent, the generators of four of them,
  the session's figures and the other texts that went with the briefs; its subfolders hold what went with the briefs
  of Phases 2b, 2c, 2d and 5 and, for each stopped commit attempt, its brief, its other inputs and the session's
  texts as then placed. In `process/subagent_staging/`: byte copies of the map, the manifest and the left-out list
  of the subagent's last staging tree. In `process/subagent_files_of_commit_attempt_1/` and the folders numbered
  after it: the session's copies of the subagent's logs and files of each stopped commit attempt (items 17 onwards).
  The other files at the top level of `process/` are the session's scripts, templates and source texts, among them
  the tools with which it made the verbatim record, the figures for the briefs, this README and the commit message,
  took texts from its own record, audited the subagent's record and staged, and its check of the commit.

## What the checks show, and their limits

- **Compiled by the pinned Lean.** The two modules, with every private helper and generated auxiliary, were compiled
  without error in the subagent's builds of the final bytes, in run 9 and in the session's isolated snapshot (by the
  subagent's failures list an earlier development compile of a scratch copy of `LastVisit.lean` had failed). That is
  the kernel check of the four theorems as stated. It says nothing about whether their hypotheses hold anywhere.
- **The focused driver** (`focused/`) audits the two modules' declarations by kernel identity, kind and defining
  module, their axiom dependencies and the four printed statements, with the rules of the accepted north-edge
  driver. A limit that one of the subagent's added controls shows: the checker's rule W9 accepts a PUBLIC generated
  constant under a target; the two modules have none (the inventories).
- **nanoda** (`nanoda/`): a checker independent of Lean's kernel in implementation, run by the session, which also
  fixed the statements and directed the work; it is not independent of the session, of Lean's elaborator or of the
  exporter, and it covers the 33 new constants with their dependency closure and nothing else.
- **The conformance files** show that the commission's statements and its two contract propositions follow from the
  four theorems and the accepted library, as Lean examples in files outside the library. They add no declaration to
  the library (the subagent's file declares abbreviations of its own, for its examples only).
- **The 49 inherited outputs** are byte-identical to the accepted ones: the accepted verifier and the seven
  inherited focused drivers, unchanged, reproduce their outputs with the new files present: the verifier in the
  session's disposable checkout, the seven drivers run from the worktree into scratch destinations. This shows
  nothing about the new theorems. The captured output of run 1 is NOT identical to the previous one; by the
  session's comparison the difference is in Lake's progress lines and in the position of 18 other lines.
- **The checks of the original checkout** are read-only git queries and content hashing by the session. They show
  that HEAD, the branch, the index and the tracked files were as before at the three times named, and that the files
  of the archived private list had their listed content. Additional untracked files are another party's work in
  progress; they are counted and nothing more.
- **The script audits of the subagent's record** read the tool inputs as submitted. They show which commands were
  submitted and when; they cannot show what a command did beyond its text.
- **Durations** say nothing about the proofs: another party's builds shared the machine.

## Failures and deviations, by party

- The session's own list: `process/my_failures.txt` (42 items, in order). Its decisions are in items A5, B2 to B4,
  D1, E3 and F3 of `process/briefs/session_figures_phase4.txt`: two modules in a new directory with two import
  paths, the last-visit condition as one hypothesis in B and C, the name `_huv` of an unused hypothesis of D, a new
  driver folder, the branch ref and the worktree registration that creating the isolated worktree added to the
  repository's shared git directory, the nanoda chain run twice, 54 of the 56 control rows not rerun after the last
  change of two comments, and the disposable checkout as a clone with a copied build directory.
- The subagent's own logs of its failures and breaches are under `subagent/`; the report's section 9 gives them with
  counts, and the bodies of its hand-backs are `process/subagent_handback_phase*.txt`.
- The session's script audits of the subagent's record, phase by phase: `process/orchestrator_transcript_audits.txt`
  (they read submitted tool inputs only).

## Not in this folder

- The export, the mutated exports and the fixtures of the nanoda check (their digests are in `nanoda/manifests/`),
  the snapshot and every compiled object.
- The disposable checkout in which run 1 ran (a clone of the worktree's branch with a copy of its build directory).
- The full listings of the re-hashes of the 12,380 tracked files (one line per file; a summary of each is here).
- The archived private list, the lists that the checks of the original checkout write, and every file that names an
  untracked file of the original checkout.
- The session's copy of the subagent's record (the audits made from it by script are in `process/`).
- The comparison of the commit's tree with its parent's, which can only be made after the commit.
