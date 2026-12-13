--- /private/tmp/claude-501/s/287161708042/scratchpad/lvs_stage_7/place/docs/m2_last_visit_support_arcs_evidence/README.md	2026-12-13 05:41:59
+++ /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/docs/m2_last_visit_support_arcs_evidence/README.md	2026-12-13 05:56:37
@@ -194,7 +194,7 @@
     report as placed. The subagent's remarks on the README, the nanoda README and the commit message were taken,
     with two exceptions that item 32 of `process/my_failures.txt` names; the reading copies are in
     `process/briefs/phase5/` and the texts here are the corrected ones. By the session's script over its last copy
-    of the subagent's record, none of the 873 tool calls up to the tenth hand-back names the original checkout
+    of the subagent's record, none of the 888 tool calls up to the eleventh hand-back names the original checkout
     (`orchestrator_checks/extra_subagent_record_calls_naming_the_original_checkout_output.txt`). The session's
     privacy counts on the tree that it staged for the first placement (699 files): no path or name of an untracked
     file of the original checkout and no agent id; eight strings shaped like an e-mail address, all of them the two
@@ -301,14 +301,34 @@
     `process/my_failures.txt`; the entry is rewritten. The same hand-back corrects the ninth one's list of what the
     subagent had read in the fourth attempt: by the session's copy of its record, its Read calls of that attempt
     take in lines 186 to 295 of this README and no line of the placed failures list. After a compaction of its
-    context at 05:35:16 the session ran ten commands before it re-read its checklist (item 40 of the same list;
+    context at 05:35:16 the session made ten Bash calls before it re-read its checklist (item 40 of the same list;
     nothing went to the subagent or into the repository in between). The session copied the subagent's four logs as
     they stood after the tenth hand-back, and the four files that the subagent wrote in the attempt, into
-    `process/subagent_files_of_commit_attempt_5/`, generated its inputs again and staged again. The tree staged for
-    the sixth placement holds one more file with the two trailer addresses, the commit message as fifth placed; the
-    session repeats its privacy counts on that tree before it places it and gives them in its hand-back to the
+    `process/subagent_files_of_commit_attempt_5/`, generated its inputs again and staged again. The session's
+    privacy counts on the tree that it staged for the sixth placement (800 files) are those of the fifth, with
+    eighteen strings shaped like an e-mail address in nine files: the ninth file is the commit message as fifth
+    placed.
+22. **The sixth placement and the sixth commit attempt (the session placed; the subagent read and stopped; message
+    05:46:05, hand-back 05:51:57).** The session copied the corrected evidence folder over the fifth-placed one with
+    one `cp -R` (05:42:45) and compared the placed files with the staged ones: 800 of 800 identical; every path of
+    the fifth placement was in the new tree, and 20 paths were new. Its sixth commit brief and the other inputs of
+    the attempt are in `process/briefs/commit_attempt_6/`, with this README, the nanoda README and the session's
+    failures list as sixth placed; the commit message as sixth placed is that folder's `commit_message.txt`. By the
+    session's audit of the subagent's record: 15 tool calls (Bash 3, Read 10, Write 1 and the hand-back), no message
+    with more than one call, no error-flagged result, no git mutation, its one Write under its scratch folder. By
+    its hand-back (`process/subagent_handback_phase11_commit_attempt_6.txt`): its checks of the state, of the placed
+    tree and of the path list passed; it tested the entries of the section on the parts of this folder against
+    listings, the entry for `orchestrator_checks/` excepted; its reading found one point, a count in item 40 of the
+    session's failures list that left open whether the session's first call after the compaction was one of the ten;
+    and it stopped before staging: nothing was added to the index and no commit was made. The point is item 41 of
+    `process/my_failures.txt`; item 40 and the sentence of item 21 above are reworded, and the session rewrote the
+    entry for `orchestrator_checks/` from a listing. The session copied the subagent's four logs as they stood after
+    the eleventh hand-back, and the four files that the subagent wrote in the attempt, into
+    `process/subagent_files_of_commit_attempt_6/`, generated its inputs again and staged again. The tree staged for
+    the seventh placement holds one more file with the two trailer addresses, the commit message as sixth placed;
+    the session repeats its privacy counts on that tree before it places it and gives them in its hand-back to the
     author. What follows this README is not in this folder: the copy of the corrected evidence folder over the
-    fifth-placed one, the subagent's reading of the corrected texts, its check of the placed tree, the staging and
+    sixth-placed one, the subagent's reading of the corrected texts, its check of the placed tree, the staging and
     the commit by the subagent's two git commands, and the session's check of the commit.
 
 ## The parts of this folder
@@ -333,7 +353,11 @@
   report with their drafts, templates, build scripts, checks and lists of claims, the outputs of its first, stopped
   staging run, its audit of its own log texts and the checks it made for its reading of the session's three texts;
   the list is a selection, not the folder's whole contents.
-- `orchestrator_checks/`: the session's check scripts as they ran and their outputs.
+- `orchestrator_checks/` (89 files, no subfolder), all the session's: its check scripts as they ran (30 Python
+  scripts, and three shell scripts kept as `.sh.txt`); three Lean files that it wrote for its checks, kept as
+  `.lean.txt`; 51 captured outputs, of those scripts and files, of two baseline builds and of checks that its
+  commands made; and two lists, `orchestrator_checks/frozen_eight.sha256` (the digests of the eight frozen files)
+  and `orchestrator_checks/lean_files_no_replay.txt` (341 Lean files, none of them a closed module).
 - `process/`: the session's clock, its failures list, its messages to the subagent, the bodies of the subagent's
   hand-backs, the session's script audits of the subagent's record and the commit message as drafted before the
   commit. In `process/briefs/`: the briefs as issued, one draft that was not sent, the generators of four of them,
@@ -377,7 +401,7 @@
 
 ## Failures and deviations, by party
 
-- The session's own list: `process/my_failures.txt` (40 items, in order). Its decisions are in items A5, B2 to B4,
+- The session's own list: `process/my_failures.txt` (41 items, in order). Its decisions are in items A5, B2 to B4,
   D1, E3 and F3 of `process/briefs/session_figures_phase4.txt`: two modules in a new directory with two import
   paths, the last-visit condition as one hypothesis in B and C, the name `_huv` of an unused hypothesis of D, a new
   driver folder, the branch ref and the worktree registration that creating the isolated worktree added to the
