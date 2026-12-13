--- /private/tmp/claude-501/s/287161708042/scratchpad/lvs_stage_4/place/docs/m2_last_visit_support_arcs_evidence/README.md	2026-12-13 04:48:17
+++ /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/docs/m2_last_visit_support_arcs_evidence/README.md	2026-12-13 05:06:24
@@ -194,7 +194,7 @@
     report as placed. The subagent's remarks on the README, the nanoda README and the commit message were taken,
     with two exceptions that item 32 of `process/my_failures.txt` names; the reading copies are in
     `process/briefs/phase5/` and the texts here are the corrected ones. By the session's script over its last copy
-    of the subagent's record, none of the 823 tool calls up to the seventh hand-back names the original checkout
+    of the subagent's record, none of the 840 tool calls up to the eighth hand-back names the original checkout
     (`orchestrator_checks/extra_subagent_record_calls_naming_the_original_checkout_output.txt`). The session's
     privacy counts on the tree that it staged for the first placement (699 files): no path or name of an untracked
     file of the original checkout and no agent id; eight strings shaped like an e-mail address, all of them the two
@@ -244,10 +244,29 @@
     the commit message, are item 36 of `process/my_failures.txt`; the four are reworded. The session copied the
     subagent's four logs as they stood after the seventh hand-back, and the four files that the subagent wrote in
     the attempt, into `process/subagent_files_of_commit_attempt_2/`, generated its inputs again and staged again.
-    The tree staged for the third placement holds one more file with the two trailer addresses, the commit message
-    as second placed; the session repeats its privacy counts on that tree before it places it and gives them in its
+    The session's privacy counts on the tree that it staged for the third placement (740 files) are those of the
+    second, with twelve strings shaped like an e-mail address in six files: the sixth file is the commit message as
+    second placed.
+19. **The third placement and the third commit attempt (the session placed; the subagent read and stopped; message
+    04:50:38, hand-back 04:56:58).** The session copied the corrected evidence folder over the second-placed one
+    with one `cp -R` (04:48:34) and compared the placed files with the staged ones: 740 of 740 identical; every path
+    of the second placement was in the new tree, and 20 paths were new. Its third commit brief and the other inputs
+    of the attempt are in `process/briefs/commit_attempt_3/`, with this README, the nanoda README and the session's
+    failures list as third placed; the commit message as third placed is that folder's `commit_message.txt`. By the
+    session's audit of the subagent's record: 17 tool calls (Bash 3, Read 12, Write 1 and the hand-back), no message
+    with more than one call, no error-flagged result, no git mutation, its one Write under its scratch folder. By
+    its hand-back (`process/subagent_handback_phase8_commit_attempt_3.txt`): its checks of the state, of the placed
+    tree and of the path list passed; its reading found two points, one in item 36 of the session's failures list (a
+    list of times that ended before the last generation of the session's inputs, and outputs called kept that are
+    not in this folder) and one in the lead of the nanoda README (a sentence on which figures and files are the run
+    of record's, contradicted by the same README), and it stopped before staging: nothing was added to the index and
+    no commit was made. The two are item 37 of `process/my_failures.txt`; both are reworded. The session copied the
+    subagent's four logs as they stood after the eighth hand-back, and the four files that the subagent wrote in the
+    attempt, into `process/subagent_files_of_commit_attempt_3/`, generated its inputs again and staged again. The
+    tree staged for the fourth placement holds one more file with the two trailer addresses, the commit message as
+    third placed; the session repeats its privacy counts on that tree before it places it and gives them in its
     hand-back to the author. What follows this README is not in this folder: the copy of the corrected evidence
-    folder over the second-placed one, the subagent's reading of the corrected texts, its check of the placed tree,
+    folder over the third-placed one, the subagent's reading of the corrected texts, its check of the placed tree,
     the one `git add` and the one `git commit`, and the session's check of the commit.
 
 ## The parts of this folder
@@ -270,8 +289,10 @@
 - `orchestrator_checks/`: the session's check scripts as they ran and their outputs.
 - `process/`: the session's clock, its failures list, the briefs as issued (`process/briefs/`), its messages to the
   subagent, the bodies of the subagent's hand-backs, the session's script audits of the subagent's record, the
-  commit message as drafted before the commit, the staging tools, and, in `process/subagent_staging/`, byte copies
-  of the map, the manifest and the left-out list of the subagent's last staging tree.
+  commit message as drafted before the commit, the staging tools, in `process/subagent_staging/` byte copies of the
+  map, the manifest and the left-out list of the subagent's last staging tree, and, in
+  `process/subagent_files_of_commit_attempt_1/` and the folders numbered after it, the session's copies of the
+  subagent's logs and files of each stopped commit attempt (items 17 onwards).
 
 ## What the checks show, and their limits
 
@@ -304,7 +325,7 @@
 
 ## Failures and deviations, by party
 
-- The session's own list: `process/my_failures.txt` (36 items, in order). Its decisions are in items A5, B2 to B4,
+- The session's own list: `process/my_failures.txt` (37 items, in order). Its decisions are in items A5, B2 to B4,
   D1, E3 and F3 of `process/briefs/session_figures_phase4.txt`: two modules in a new directory with two import
   paths, the last-visit condition as one hypothesis in B and C, the name `_huv` of an unused hypothesis of D, a new
   driver folder, the branch ref and the worktree registration that creating the isolated worktree added to the
