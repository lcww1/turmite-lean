--- /private/tmp/claude-501/s/287161708042/scratchpad/lvs_stage_3/place/docs/m2_last_visit_support_arcs_evidence/README.md	2026-12-13 04:32:53
+++ /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/docs/m2_last_visit_support_arcs_evidence/README.md	2026-12-13 04:48:34
@@ -194,7 +194,7 @@
     report as placed. The subagent's remarks on the README, the nanoda README and the commit message were taken,
     with two exceptions that item 32 of `process/my_failures.txt` names; the reading copies are in
     `process/briefs/phase5/` and the texts here are the corrected ones. By the session's script over its last copy
-    of the subagent's record, none of the 807 tool calls up to the sixth hand-back names the original checkout
+    of the subagent's record, none of the 823 tool calls up to the seventh hand-back names the original checkout
     (`orchestrator_checks/extra_subagent_record_calls_naming_the_original_checkout_output.txt`). The session's
     privacy counts on the tree that it staged for the first placement (699 files): no path or name of an untracked
     file of the original checkout and no agent id; eight strings shaped like an e-mail address, all of them the two
@@ -226,12 +226,29 @@
     of the logs under `subagent/logs/` are now prefixes of their sources
     (`orchestrator_checks/check_subagent_stage_output.txt`); the session copied those four logs as they stood after
     the sixth hand-back, and the four files that the subagent wrote in the attempt, into
-    `process/subagent_files_of_commit_attempt_1/`. The tree staged for the second placement holds one more file with
-    the two trailer addresses, the commit message as first placed; the session repeats its privacy counts on that
-    tree before it places it and gives them in its hand-back to the author. What follows this README is not in this
-    folder: the copy of the corrected evidence folder over the first-placed one, the subagent's reading of the
-    corrected texts, its check of the placed tree, the one `git add` and the one `git commit`, and the session's
-    check of the commit.
+    `process/subagent_files_of_commit_attempt_1/`. The session's privacy counts on the tree that it staged for the
+    second placement (720 files) are those of the first, with ten strings shaped like an e-mail address in five
+    files: the fifth file is the commit message as first placed.
+18. **The second placement and the second commit attempt (the session placed; the subagent read and stopped; message
+    04:35:57, hand-back 04:42:33).** The session copied the corrected evidence folder over the first-placed one with
+    one `cp -R` (04:33:16) and compared the placed files with the staged ones: 720 of 720 identical; every path of
+    the first placement was in the new tree, and 21 paths were new. Its second commit brief and the other inputs of
+    the attempt are in `process/briefs/commit_attempt_2/`, with this README, the nanoda README and the session's
+    failures list as second placed; the commit message as second placed is that folder's `commit_message.txt`. By
+    the session's audit of the subagent's record: 16 tool calls (Bash 3, Read 11, Write 1 and the hand-back), no
+    message with more than one call, no error-flagged result, no git mutation, its one Write under its scratch
+    folder. By its hand-back (`process/subagent_handback_phase7_commit_attempt_2.txt`): its checks of the state, of
+    the placed tree and of the path list passed; its reading found one factual error, in the nanoda README (the
+    number of the session's comparisons of the snapshot with the worktree), and it stopped before staging, with no
+    `git add` and no `git commit`. That finding, and three sentences of the same kind that the session then found in
+    the commit message, are item 36 of `process/my_failures.txt`; the four are reworded. The session copied the
+    subagent's four logs as they stood after the seventh hand-back, and the four files that the subagent wrote in
+    the attempt, into `process/subagent_files_of_commit_attempt_2/`, generated its inputs again and staged again.
+    The tree staged for the third placement holds one more file with the two trailer addresses, the commit message
+    as second placed; the session repeats its privacy counts on that tree before it places it and gives them in its
+    hand-back to the author. What follows this README is not in this folder: the copy of the corrected evidence
+    folder over the second-placed one, the subagent's reading of the corrected texts, its check of the placed tree,
+    the one `git add` and the one `git commit`, and the session's check of the commit.
 
 ## The parts of this folder
 
@@ -287,7 +304,7 @@
 
 ## Failures and deviations, by party
 
-- The session's own list: `process/my_failures.txt` (35 items, in order). Its decisions are in items A5, B2 to B4,
+- The session's own list: `process/my_failures.txt` (36 items, in order). Its decisions are in items A5, B2 to B4,
   D1, E3 and F3 of `process/briefs/session_figures_phase4.txt`: two modules in a new directory with two import
   paths, the last-visit condition as one hypothesis in B and C, the name `_huv` of an unused hypothesis of D, a new
   driver folder, the branch ref and the worktree registration that creating the isolated worktree added to the
