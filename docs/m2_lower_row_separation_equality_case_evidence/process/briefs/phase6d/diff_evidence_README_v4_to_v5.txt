--- evidence_README_v4.md
+++ evidence_README_v5.md
@@ -206,7 +206,9 @@
   (`my_process_commands_output.txt`); the listing of the session's commands that name its nanoda work folder
   (`my_nanoda_folder_calls_output.txt`); the subagent's commands that name a repository path in relative form, by
   phase (`relative_paths_by_phase_output.txt`); the text of the one tool result of the subagent's record that the
-  harness refused (`error_results_phase4_output.txt`); the searches for `#eval` and `#reduce`
+  harness refused (`error_results_phase4_output.txt`); the compaction marks in the session's copies of the
+  subagent's record, beside the stamps of its hand-back calls (`subagent_compaction_marks_output.txt`); the
+  searches for `#eval` and `#reduce`
   (`no_eval_check_output.txt` and, before the placement, `no_eval_check_before_placement_output.txt`); the session's
   own note on the paper parts, written before the subagent's text on them existed (`session_note_lrs.md`), and its
   findings on the subagent's first text (`findings_on_paper_v1.md`); the session's citation check of the report
@@ -215,9 +217,9 @@
   trees (`check_subagent_stage_*_output.txt`). The scripts that made these outputs are in this folder or in
   `process/`; the state-check script is not placed (last section).
 - **`process/`** holds how the work went:
-  the briefs with their input files (`briefs/`; among the inputs are the session's figures and their addendum,
-  its review of the report's first version and the versions of this README, of `nanoda/README.md` and of the commit
-  message that the subagent read), the session's messages to the subagent (`messages_to_subagent.txt`), its clock
+  the briefs with their input files (`briefs/`; among them the session's figures and their addenda, its reviews of the
+  report's first three versions and the versions of this README, of `nanoda/README.md` and of the commit message that
+  the subagent read), the session's messages to the subagent (`messages_to_subagent.txt`), its clock
   (`orchestrator_clock.txt`), its script audits of the subagent's record (`orchestrator_transcript_audits.txt`), its
   own failure list (`my_failures.txt`), its decisions on the subagent's readings of its texts
   (`session_decisions_on_readings.txt`), the bodies of the subagent's hand-backs from its stop in Phase 4 on, taken
@@ -302,14 +304,17 @@
    paper premise of an EARLIER note (`docs/m2_rho_ge_four_audit_corrections_note.md`, its §1) — δ(q★) = 1 for the
    south half-edge of the top-right cell, with that cell's mask membership and south–west arc — which this
    milestone cites and does not re-derive; the report states under which hypotheses that premise was written.
-   The only mechanical checks of those paper steps in this folder are the quotation checks
-   (`orchestrator_checks/cite_check_output.txt`, the session's, and the subagent's own under `subagent/report/`):
-   those test that each quoted clause stands in the named line, not that a deduction is right. Two further
-   mechanical checks read no step: they show only that the text of sections 5 and 6 did not change from the
-   report's second version on. They are the subagent's comparison of those sections in the second and third
-   versions and its difference between the third and fourth versions (under `subagent/report/`), and the digests
-   of the session's own extracts (`process/briefs/phase6b/session_review_of_main_text_v3.txt` for the second and
-   third versions, item S'' of `process/briefs/phase6c/session_figures_addendum_4.txt` for the fourth). Beyond
+   The only mechanical checks of those paper steps test citations, not deductions. They are the quotation checks
+   (`orchestrator_checks/cite_check_output.txt`, the session's, and the subagent's own under `subagent/report/`),
+   which test that each quoted clause stands in the named line, and the session's check of 36 declaration citations of
+   sections 4, 5 and 6 in the report's first version (the number it checked, not a count of all), each for whether the
+   cited line holds the named declaration; that check is reported in
+   `process/briefs/phase5/session_review_of_main_text_v1.txt`, and its output was displayed and not kept as a file.
+   Two further mechanical checks read no step: they show only that the text of sections 5 and 6 did not change from
+   the report's second version on. They are the subagent's comparison of those sections in the second and third
+   versions and its difference between the third and fourth versions (under `subagent/report/`), and the digests of
+   the session's own extracts (`process/briefs/phase6b/session_review_of_main_text_v3.txt` for the second and third
+   versions, item S'' of `process/briefs/phase6c/session_figures_addendum_4.txt` for the fourth). Beyond
    these the folder holds readings by the two parties, which are not proofs: the session's own note on these parts
    (`orchestrator_checks/session_note_lrs.md`), its findings on the subagent's first text
    (`orchestrator_checks/findings_on_paper_v1.md`), its reviews of the report's first and second versions
@@ -335,8 +340,23 @@
   in Phase 4b; one at 15:21:20 in Phase 5); six commands that name a repository path in relative form (two log
   lines in Phase 1; the four run commands of Phase 3, which the brief excepted); one `python3 --version` without
   `-I` in Phase 2, which runs no script; no command without the leading `cd`, none with a second `cd`, no git
-  mutation, no network command, no `rm`. Its own logs under `subagent/logs/` list its breaches and failed commands,
-  among them some that these audits do not count; section 9 of the report sets the two side by side.
+  mutation, no network command, no `rm`. From there to the hand-back of Phase 6c the same audits add one
+  error-flagged result (an Edit that changed nothing, 15:54:43, in Phase 6) and one message with two tool calls
+  (two Write calls on files of its scratch folder, in Phase 6c), and nothing else of these kinds. Its own logs
+  under `subagent/logs/` list its breaches and failed commands, among them some that these audits do not count;
+  section 9 of the report sets the two side by side up to Phase 5. The placed logs end at 16:11:09, in Phase 6b;
+  what the subagent reported later stands in its hand-backs.
+- **The subagent's compactions.** By the marks in the session's copies of the subagent's record
+  (`orchestrator_checks/subagent_compaction_marks_output.txt`) its context was compacted twice up to its hand-back of
+  Phase 6c: at 13:52:05, in Phase 4b, and at 16:24:50, in Phase 6c, after the session's message for that phase had
+  reached it (16:22:52) and before its first tool call of the phase (16:25:36). Its hand-back of Phase 6c
+  (`process/subagent_handback_phase6c.txt`, items 0 and 6) dates the second compaction into Phase 6b, before its
+  hand-back of that phase (16:11:51), and on that ground calls two statements of that hand-back false: its "No
+  compaction" and its "None of any kind" for failures, breaches and harness displays. The record does not bear this
+  out: the copy taken after the Phase 6b hand-back holds one mark only, and in the later copy no tool call lies
+  between that hand-back and the second mark. The session put this to the subagent, with the listing, in the brief of
+  Phase 6d (`process/briefs/phase6d/brief_lrs_phase6d.md`); the subagent's answer is in its hand-back of that phase
+  (`process/subagent_handback_phase6d.txt`).
 - **The session**: `process/my_failures.txt` lists its own failures, slips and corrections in order. Among them: a
   read-only search with a wildcard over the top-level Lean files, against its own rule (item 2); a wrong sentence
   about its own note in its findings file, found by the subagent (items 9 and 17); a display command that a
