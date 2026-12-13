--- /private/tmp/claude-501/s/287161708042/scratchpad/lvs_stage_6/place/docs/m2_last_visit_support_arcs_evidence/README.md	2026-12-13 05:22:46
+++ /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/docs/m2_last_visit_support_arcs_evidence/README.md	2026-12-13 05:42:45
@@ -194,7 +194,7 @@
     report as placed. The subagent's remarks on the README, the nanoda README and the commit message were taken,
     with two exceptions that item 32 of `process/my_failures.txt` names; the reading copies are in
     `process/briefs/phase5/` and the texts here are the corrected ones. By the session's script over its last copy
-    of the subagent's record, none of the 856 tool calls up to the ninth hand-back names the original checkout
+    of the subagent's record, none of the 873 tool calls up to the tenth hand-back names the original checkout
     (`orchestrator_checks/extra_subagent_record_calls_naming_the_original_checkout_output.txt`). The session's
     privacy counts on the tree that it staged for the first placement (699 files): no path or name of an untracked
     file of the original checkout and no agent id; eight strings shaped like an e-mail address, all of them the two
@@ -282,11 +282,33 @@
     staging: nothing was added to the index and no commit was made. The three are item 38 of
     `process/my_failures.txt`; all are corrected. The session copied the subagent's four logs as they stood after
     the ninth hand-back, and the four files that the subagent wrote in the attempt, into
-    `process/subagent_files_of_commit_attempt_4/`, generated its inputs again and staged again. The tree staged for
-    the fifth placement holds one more file with the two trailer addresses, the commit message as fourth placed; the
+    `process/subagent_files_of_commit_attempt_4/`, generated its inputs again and staged again. The session's
+    privacy counts on the tree that it staged for the fifth placement (780 files) are those of the fourth, with
+    sixteen strings shaped like an e-mail address in eight files: the eighth file is the commit message as fourth
+    placed.
+21. **The fifth placement and the fifth commit attempt (the session placed; the subagent read and stopped; message
+    05:25:59, hand-back 05:32:51).** The session copied the corrected evidence folder over the fourth-placed one
+    with one `cp -R` (05:23:04) and compared the placed files with the staged ones: 780 of 780 identical; every path
+    of the fourth placement was in the new tree, and 20 paths were new. Its fifth commit brief and the other inputs
+    of the attempt are in `process/briefs/commit_attempt_5/`, with this README, the nanoda README and the session's
+    failures list as fifth placed; the commit message as fifth placed is that folder's `commit_message.txt`. By the
+    session's audit of the subagent's record: 17 tool calls (Bash 5, Read 10, Write 1 and the hand-back), no message
+    with more than one call, no error-flagged result, no git mutation, its one Write under its scratch folder. By
+    its hand-back (`process/subagent_handback_phase10_commit_attempt_5.txt`): its checks of the state, of the placed
+    tree and of the path list passed; its reading found one point, this README's entry for `subagent/` in the
+    section on the parts of this folder, which gave a list of kinds as that folder's contents; and it stopped before
+    staging: nothing was added to the index and no commit was made. The point is item 39 of
+    `process/my_failures.txt`; the entry is rewritten. The same hand-back corrects the ninth one's list of what the
+    subagent had read in the fourth attempt: by the session's copy of its record, its Read calls of that attempt
+    take in lines 186 to 295 of this README and no line of the placed failures list. After a compaction of its
+    context at 05:35:16 the session ran ten commands before it re-read its checklist (item 40 of the same list;
+    nothing went to the subagent or into the repository in between). The session copied the subagent's four logs as
+    they stood after the tenth hand-back, and the four files that the subagent wrote in the attempt, into
+    `process/subagent_files_of_commit_attempt_5/`, generated its inputs again and staged again. The tree staged for
+    the sixth placement holds one more file with the two trailer addresses, the commit message as fifth placed; the
     session repeats its privacy counts on that tree before it places it and gives them in its hand-back to the
     author. What follows this README is not in this folder: the copy of the corrected evidence folder over the
-    fourth-placed one, the subagent's reading of the corrected texts, its check of the placed tree, the staging and
+    fifth-placed one, the subagent's reading of the corrected texts, its check of the placed tree, the staging and
     the commit by the subagent's two git commands, and the session's check of the commit.
 
 ## The parts of this folder
@@ -301,11 +323,16 @@
 - `focused/` and `focused_run/`: the same for the NEW driver — the focused evidence of the four new theorems.
 - `repository_build_run/`: the repository build of record.
 - `nanoda/`: the session's exporter and nanoda check, with its own README.
-- `subagent/`: the subagent's logs, builds, conformance files, inventories, driver development, controls and its
-  files for the runs of record, among them the comparisons and the summaries (the runs' own records are the `_run`
-  folders above); in `subagent/phase4/` and `subagent/phase5/` the two versions of the report with their drafts,
-  templates, build scripts, checks and lists of claims, the outputs of its first, stopped staging run, its audit of
-  its own log texts and the checks it made for its reading of the session's three texts.
+- `subagent/` (334 files): files of the subagent's scratch folder, copied by its staging script;
+  `process/subagent_staging/stage_map.tsv` names the source of each file that it staged, and
+  `process/subagent_staging/left_out.txt` what it left out. The subfolders: `subagent/logs/` (its four logs as they
+  stood at that staging); `subagent/phase1/`, `subagent/phase2/`, `subagent/phase2d/`, `subagent/phase4/` and
+  `subagent/phase5/` (by the phase of the work); `subagent/controls/`; `subagent/runs_of_record/` (the runs' own
+  records are the `_run` folders above). Among these files are its builds, conformance files, inventories, the
+  driver's development, its controls, its comparisons and summaries for the runs of record, the two versions of the
+  report with their drafts, templates, build scripts, checks and lists of claims, the outputs of its first, stopped
+  staging run, its audit of its own log texts and the checks it made for its reading of the session's three texts;
+  the list is a selection, not the folder's whole contents.
 - `orchestrator_checks/`: the session's check scripts as they ran and their outputs.
 - `process/`: the session's clock, its failures list, its messages to the subagent, the bodies of the subagent's
   hand-backs, the session's script audits of the subagent's record and the commit message as drafted before the
@@ -350,7 +377,7 @@
 
 ## Failures and deviations, by party
 
-- The session's own list: `process/my_failures.txt` (38 items, in order). Its decisions are in items A5, B2 to B4,
+- The session's own list: `process/my_failures.txt` (40 items, in order). Its decisions are in items A5, B2 to B4,
   D1, E3 and F3 of `process/briefs/session_figures_phase4.txt`: two modules in a new directory with two import
   paths, the last-visit condition as one hypothesis in B and C, the name `_huv` of an unused hypothesis of D, a new
   driver folder, the branch ref and the worktree registration that creating the isolated worktree added to the
