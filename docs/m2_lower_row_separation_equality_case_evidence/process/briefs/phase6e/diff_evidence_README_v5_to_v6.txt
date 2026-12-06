--- evidence_README_v5.md
+++ evidence_README_v6.md
@@ -206,9 +206,9 @@
   (`my_process_commands_output.txt`); the listing of the session's commands that name its nanoda work folder
   (`my_nanoda_folder_calls_output.txt`); the subagent's commands that name a repository path in relative form, by
   phase (`relative_paths_by_phase_output.txt`); the text of the one tool result of the subagent's record that the
-  harness refused (`error_results_phase4_output.txt`); the compaction marks in the session's copies of the
-  subagent's record, beside the stamps of its hand-back calls (`subagent_compaction_marks_output.txt`); the
-  searches for `#eval` and `#reduce`
+  harness refused (`error_results_phase4_output.txt`); the compaction marks in the session's copies of the subagent's
+  record, beside the stamps of the messages that started or resumed it, of its hand-back calls and of the tool calls
+  on either side of each mark (`subagent_compaction_marks_output.txt`); the searches for `#eval` and `#reduce`
   (`no_eval_check_output.txt` and, before the placement, `no_eval_check_before_placement_output.txt`); the session's
   own note on the paper parts, written before the subagent's text on them existed (`session_note_lrs.md`), and its
   findings on the subagent's first text (`findings_on_paper_v1.md`); the session's citation check of the report
@@ -340,23 +340,25 @@
   in Phase 4b; one at 15:21:20 in Phase 5); six commands that name a repository path in relative form (two log
   lines in Phase 1; the four run commands of Phase 3, which the brief excepted); one `python3 --version` without
   `-I` in Phase 2, which runs no script; no command without the leading `cd`, none with a second `cd`, no git
-  mutation, no network command, no `rm`. From there to the hand-back of Phase 6c the same audits add one
-  error-flagged result (an Edit that changed nothing, 15:54:43, in Phase 6) and one message with two tool calls
-  (two Write calls on files of its scratch folder, in Phase 6c), and nothing else of these kinds. Its own logs
-  under `subagent/logs/` list its breaches and failed commands, among them some that these audits do not count;
-  section 9 of the report sets the two side by side up to Phase 5. The placed logs end at 16:11:09, in Phase 6b;
-  what the subagent reported later stands in its hand-backs.
+  mutation, no network command, no `rm`. From there to the hand-back of Phase 6d the same audits add two error-flagged
+  results (an Edit that changed nothing, 15:54:43, in Phase 6; a Bash call at 17:01:35 in Phase 6d) and two messages
+  with two tool calls each (two Write calls in Phase 6c; an Edit and a Bash call in Phase 6d; every Write and Edit on
+  a file of its scratch folder), and nothing else of these kinds; for a phase after that, the audits file and the
+  subagent's hand-back of the phase are the record. Its own logs under `subagent/logs/` list its breaches and failed
+  commands, among them some that these audits do not count; section 9 of the report sets the two side by side up to
+  Phase 5. The placed logs end at 16:11:09, in Phase 6b; what the subagent reported later stands in its hand-backs.
 - **The subagent's compactions.** By the marks in the session's copies of the subagent's record
   (`orchestrator_checks/subagent_compaction_marks_output.txt`) its context was compacted twice up to its hand-back of
   Phase 6c: at 13:52:05, in Phase 4b, and at 16:24:50, in Phase 6c, after the session's message for that phase had
   reached it (16:22:52) and before its first tool call of the phase (16:25:36). Its hand-back of Phase 6c
   (`process/subagent_handback_phase6c.txt`, items 0 and 6) dates the second compaction into Phase 6b, before its
   hand-back of that phase (16:11:51), and on that ground calls two statements of that hand-back false: its "No
-  compaction" and its "None of any kind" for failures, breaches and harness displays. The record does not bear this
-  out: the copy taken after the Phase 6b hand-back holds one mark only, and in the later copy no tool call lies
-  between that hand-back and the second mark. The session put this to the subagent, with the listing, in the brief of
-  Phase 6d (`process/briefs/phase6d/brief_lrs_phase6d.md`); the subagent's answer is in its hand-back of that phase
-  (`process/subagent_handback_phase6d.txt`).
+  compaction" and its "None of any kind" for failures, breaches and harness displays. The record contradicts this: the
+  copy taken after the Phase 6b hand-back holds one mark only, and in the later copy no tool call lies between that
+  hand-back and the second mark. The session put this to the subagent, with the listing, in the brief of Phase 6d
+  (`process/briefs/phase6d/brief_lrs_phase6d.md`). In its hand-back of that phase
+  (`process/subagent_handback_phase6d.txt`, item 0) the subagent accepts the dating by the stamps, lists the sentences
+  of its Phase 6c hand-back that it withdraws, and says that the two statements of its Phase 6b hand-back stand.
 - **The session**: `process/my_failures.txt` lists its own failures, slips and corrections in order. Among them: a
   read-only search with a wildcard over the top-level Lean files, against its own rule (item 2); a wrong sentence
   about its own note in its findings file, found by the subagent (items 9 and 17); a display command that a
@@ -379,5 +381,8 @@
 untracked entries, and its three baseline lists (the tracked list can be rebuilt from the parent commit; the digest
 of the private list is in `orchestrator_checks/untracked_list_digest.txt`); the names of the author's untracked
 files. Of the subagent's scratch files, those that `process/subagent_staging/left_out.txt` lists, each with its
-reason. Among them: its status outputs, which name untracked files of the author; the inputs of
-its controls and the files of the development destination (digest listings stand for them).
+reason. Among them: its status outputs, which name untracked files of the author; the inputs of its controls and the
+files of the development destination (digest listings stand for them). Also not here, and not named by that list: the
+files the subagent made after its staging tree was fixed (16:11:09), namely its later logs, its differences of the
+session's later texts, the digests of its later state checks and further status outputs, which name untracked files of
+the author; what matters of them stands in its hand-backs.
