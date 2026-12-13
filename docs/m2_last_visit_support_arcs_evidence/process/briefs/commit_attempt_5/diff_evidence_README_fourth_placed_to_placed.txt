--- /private/tmp/claude-501/s/287161708042/scratchpad/lvs_stage_5/place/docs/m2_last_visit_support_arcs_evidence/README.md	2026-12-13 05:06:05
+++ /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/docs/m2_last_visit_support_arcs_evidence/README.md	2026-12-13 05:23:04
@@ -194,7 +194,7 @@
     report as placed. The subagent's remarks on the README, the nanoda README and the commit message were taken,
     with two exceptions that item 32 of `process/my_failures.txt` names; the reading copies are in
     `process/briefs/phase5/` and the texts here are the corrected ones. By the session's script over its last copy
-    of the subagent's record, none of the 840 tool calls up to the eighth hand-back names the original checkout
+    of the subagent's record, none of the 856 tool calls up to the ninth hand-back names the original checkout
     (`orchestrator_checks/extra_subagent_record_calls_naming_the_original_checkout_output.txt`). The session's
     privacy counts on the tree that it staged for the first placement (699 files): no path or name of an untracked
     file of the original checkout and no agent id; eight strings shaped like an e-mail address, all of them the two
@@ -263,11 +263,31 @@
     no commit was made. The two are item 37 of `process/my_failures.txt`; both are reworded. The session copied the
     subagent's four logs as they stood after the eighth hand-back, and the four files that the subagent wrote in the
     attempt, into `process/subagent_files_of_commit_attempt_3/`, generated its inputs again and staged again. The
-    tree staged for the fourth placement holds one more file with the two trailer addresses, the commit message as
-    third placed; the session repeats its privacy counts on that tree before it places it and gives them in its
-    hand-back to the author. What follows this README is not in this folder: the copy of the corrected evidence
-    folder over the third-placed one, the subagent's reading of the corrected texts, its check of the placed tree,
-    the one `git add` and the one `git commit`, and the session's check of the commit.
+    session's privacy counts on the tree that it staged for the fourth placement (760 files) are those of the third,
+    with fourteen strings shaped like an e-mail address in seven files: the seventh file is the commit message as
+    third placed.
+20. **The fourth placement and the fourth commit attempt (the session placed; the subagent read and stopped; message
+    05:09:04, hand-back 05:16:20).** The session copied the corrected evidence folder over the third-placed one with
+    one `cp -R` (05:06:24) and compared the placed files with the staged ones: 760 of 760 identical; every path of
+    the third placement was in the new tree, and 20 paths were new. Its fourth commit brief and the other inputs of
+    the attempt are in `process/briefs/commit_attempt_4/`, with this README, the nanoda README and the session's
+    failures list as fourth placed; the commit message as fourth placed is that folder's `commit_message.txt`. By
+    the session's audit of the subagent's record: 16 tool calls (Bash 4, Read 10, Write 1 and the hand-back), no
+    message with more than one call, no error-flagged result, no git mutation, its one Write under its scratch
+    folder. By its hand-back (`process/subagent_handback_phase9_commit_attempt_4.txt`): its checks of the state, of
+    the placed tree and of the path list passed; its reading found three points: a statement of its own eighth
+    hand-back that item 37 of the session's failures list repeated and that the ninth corrects (in which attempts it
+    had read the lead of the nanoda README), the commit message's division of the files under `process/` by party,
+    and this README's entry for `process/` in the section on the parts of this folder; and it stopped before
+    staging: nothing was added to the index and no commit was made. The three are item 38 of
+    `process/my_failures.txt`; all are corrected. The session copied the subagent's four logs as they stood after
+    the ninth hand-back, and the four files that the subagent wrote in the attempt, into
+    `process/subagent_files_of_commit_attempt_4/`, generated its inputs again and staged again. The tree staged for
+    the fifth placement holds one more file with the two trailer addresses, the commit message as fourth placed; the
+    session repeats its privacy counts on that tree before it places it and gives them in its hand-back to the
+    author. What follows this README is not in this folder: the copy of the corrected evidence folder over the
+    fourth-placed one, the subagent's reading of the corrected texts, its check of the placed tree, the staging and
+    the commit by the subagent's two git commands, and the session's check of the commit.
 
 ## The parts of this folder
 
@@ -287,12 +307,17 @@
   templates, build scripts, checks and lists of claims, the outputs of its first, stopped staging run, its audit of
   its own log texts and the checks it made for its reading of the session's three texts.
 - `orchestrator_checks/`: the session's check scripts as they ran and their outputs.
-- `process/`: the session's clock, its failures list, the briefs as issued (`process/briefs/`), its messages to the
-  subagent, the bodies of the subagent's hand-backs, the session's script audits of the subagent's record, the
-  commit message as drafted before the commit, the staging tools, in `process/subagent_staging/` byte copies of the
-  map, the manifest and the left-out list of the subagent's last staging tree, and, in
-  `process/subagent_files_of_commit_attempt_1/` and the folders numbered after it, the session's copies of the
-  subagent's logs and files of each stopped commit attempt (items 17 onwards).
+- `process/`: the session's clock, its failures list, its messages to the subagent, the bodies of the subagent's
+  hand-backs, the session's script audits of the subagent's record and the commit message as drafted before the
+  commit. In `process/briefs/`: the briefs as issued, one draft that was not sent, the generators of four of them,
+  the session's figures and the other texts that went with the briefs; its subfolders hold what went with the briefs
+  of Phases 2b, 2c, 2d and 5 and, for each stopped commit attempt, its brief, its other inputs and the session's
+  texts as then placed. In `process/subagent_staging/`: byte copies of the map, the manifest and the left-out list
+  of the subagent's last staging tree. In `process/subagent_files_of_commit_attempt_1/` and the folders numbered
+  after it: the session's copies of the subagent's logs and files of each stopped commit attempt (items 17 onwards).
+  The other files at the top level of `process/` are the session's scripts, templates and source texts, among them
+  the tools with which it made the verbatim record, the figures for the briefs, this README and the commit message,
+  took texts from its own record, audited the subagent's record and staged, and its check of the commit.
 
 ## What the checks show, and their limits
 
@@ -325,7 +350,7 @@
 
 ## Failures and deviations, by party
 
-- The session's own list: `process/my_failures.txt` (37 items, in order). Its decisions are in items A5, B2 to B4,
+- The session's own list: `process/my_failures.txt` (38 items, in order). Its decisions are in items A5, B2 to B4,
   D1, E3 and F3 of `process/briefs/session_figures_phase4.txt`: two modules in a new directory with two import
   paths, the last-visit condition as one hypothesis in B and C, the name `_huv` of an unused hypothesis of D, a new
   driver folder, the branch ref and the worktree registration that creating the isolated worktree added to the
