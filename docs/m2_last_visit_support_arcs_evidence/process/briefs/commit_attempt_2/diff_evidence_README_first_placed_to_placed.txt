--- /private/tmp/claude-501/s/287161708042/scratchpad/lvs_stage_2/place/docs/m2_last_visit_support_arcs_evidence/README.md	2026-12-13 04:07:02
+++ /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/docs/m2_last_visit_support_arcs_evidence/README.md	2026-12-13 04:33:16
@@ -185,27 +185,53 @@
     version has 1,070 lines; the final staging tree 418 files.
 16. **The session's checks of the second version and of the final staging tree; the remarks taken (2026-12-13).**
     Its citation check found all 109 tagged quotations in the named lines of their sources (93 of the verbatim
-    record, 16 of repository files); its declaration-citation check found the name in the cited line for all 57
-    citations; its mechanical text check passed; the differences between the two versions, with the commission tags
-    set aside, are 22 hunks, each read against the twelve findings and the further changes that the fifth hand-back
-    lists. The staging tree: 415 of 418 files identical to their sources and the three logs prefixes of their grown
-    sources; the manifest matches 418 of 418; privacy counts 0 in each of six keys on the tree and on the text. The
-    second version is the report as placed. The subagent's remarks on the README, the nanoda README and the commit
-    message were taken, with two exceptions that item 32 of `process/my_failures.txt` names; the reading copies are
-    in `process/briefs/phase5/` and the texts here are the corrected ones. By the session's script over its last
-    copy of the subagent's record, none of the 789 tool calls up to the fifth hand-back names the original checkout
+    record, 16 of repository files); its declaration-citation check found the name in the cited line for all 58
+    citations (as corrected after the first commit attempt, item 17; its first run had counted 57); its mechanical
+    text check passed; the differences between the two versions, with the commission tags set aside, are 22 hunks,
+    each read against the twelve findings and the further changes that the fifth hand-back lists. The staging tree:
+    415 of 418 files identical to their sources and the three logs prefixes of their grown sources; the manifest
+    matches 418 of 418; privacy counts 0 in each of six keys on the tree and on the text. The second version is the
+    report as placed. The subagent's remarks on the README, the nanoda README and the commit message were taken,
+    with two exceptions that item 32 of `process/my_failures.txt` names; the reading copies are in
+    `process/briefs/phase5/` and the texts here are the corrected ones. By the session's script over its last copy
+    of the subagent's record, none of the 807 tool calls up to the sixth hand-back names the original checkout
     (`orchestrator_checks/extra_subagent_record_calls_naming_the_original_checkout_output.txt`). The session's
-    privacy counts on its own staged tree, taken once before this README was last regenerated (699 files): no path
-    or name of an untracked file of the original checkout and no agent id; eight strings shaped like an e-mail
-    address, all of them the two addresses of the commit message's standing trailer lines, in four files
-    (`process/commit_message.txt`, its template with keys, its reading copy under `process/briefs/phase5/`, and the
-    session's commit check `process/verify_commit_lvs.py`, which holds the expected trailers); and one match of the
-    pattern for a pasted-content tag, the regular expression in `process/extract_commission_lvs.py` that recognises
-    the tag and holds no id. The third read-only check of the original checkout (taken 04:01:31): HEAD, branch,
-    index and tracked files as before; the private baseline 1,514 files with the listed content and the same digest;
-    additional untracked files, by aggregate count only, 450. What follows this README is not in this folder: the
-    subagent's reading of the corrected texts, its check of the placed tree, the one `git add` and the one `git
-    commit`, and the session's check of the commit.
+    privacy counts on the tree that it staged for the first placement (699 files): no path or name of an untracked
+    file of the original checkout and no agent id; eight strings shaped like an e-mail address, all of them the two
+    addresses of the commit message's standing trailer lines, in four files (`process/commit_message.txt`, its
+    template with keys, its reading copy under `process/briefs/phase5/`, and the session's commit check
+    `process/verify_commit_lvs.py`, which holds the expected trailers); and one match of the pattern for a
+    pasted-content tag, the regular expression in `process/extract_commission_lvs.py` that recognises the tag and
+    holds no id. The third read-only check of the original checkout (taken 04:01:31): HEAD, branch, index and
+    tracked files as before; the private baseline 1,514 files with the listed content and the same digest;
+    additional untracked files, by aggregate count only, 450.
+17. **The first placement and the first commit attempt (the session placed; the subagent read and stopped; message
+    04:10:05, hand-back 04:19:52).** The session copied its staged evidence folder (04:07:16) and the report
+    (04:07:20) into the worktree with two `cp` commands and compared the placed files with the staged ones: 699 of
+    699 identical. Its brief, its decisions on the subagent's remarks and the other inputs of the attempt are in
+    `process/briefs/commit_attempt_1/`, with this README and the session's failures list as first placed; the commit
+    message as first placed is that folder's `commit_message.txt`. By the session's audit of the subagent's record:
+    18 tool calls (Bash 5, Read 11, Write 1 and the hand-back), no message with more than one call, no error-flagged
+    result, no git mutation, its one Write under its scratch folder. By its hand-back
+    (`process/subagent_handback_phase6_commit_attempt_1.txt`): its checks of the state, of the placed tree and of
+    the path list passed; its reading found four points in the session's texts, and it stopped before staging, with
+    no `git add` and no `git commit`. The four points are item 34 of `process/my_failures.txt`. The session checked
+    each against its copy of the subagent's record and its own scripts and corrected the commit message, this README
+    (the count of 58 in item 16) and its declaration-citation check. The first version of that check and its output
+    on the report's second version are kept
+    (`orchestrator_checks/decl_cite_check_lvs_first_version_ascii_names_only.py`,
+    `orchestrator_checks/decl_cite_check_output_v2_first_run_ascii_names_only.txt`); the output on the first version
+    of the report, `orchestrator_checks/decl_cite_check_output_v1.txt`, is also of the check's first version. The
+    session then generated its inputs again and staged again. The subagent's logs grew in the attempt, so that four
+    of the logs under `subagent/logs/` are now prefixes of their sources
+    (`orchestrator_checks/check_subagent_stage_output.txt`); the session copied those four logs as they stood after
+    the sixth hand-back, and the four files that the subagent wrote in the attempt, into
+    `process/subagent_files_of_commit_attempt_1/`. The tree staged for the second placement holds one more file with
+    the two trailer addresses, the commit message as first placed; the session repeats its privacy counts on that
+    tree before it places it and gives them in its hand-back to the author. What follows this README is not in this
+    folder: the copy of the corrected evidence folder over the first-placed one, the subagent's reading of the
+    corrected texts, its check of the placed tree, the one `git add` and the one `git commit`, and the session's
+    check of the commit.
 
 ## The parts of this folder
 
@@ -261,7 +287,7 @@
 
 ## Failures and deviations, by party
 
-- The session's own list: `process/my_failures.txt` (33 items, in order). Its decisions are in items A5, B2 to B4,
+- The session's own list: `process/my_failures.txt` (35 items, in order). Its decisions are in items A5, B2 to B4,
   D1, E3 and F3 of `process/briefs/session_figures_phase4.txt`: two modules in a new directory with two import
   paths, the last-visit condition as one hypothesis in B and C, the name `_huv` of an unused hypothesis of D, a new
   driver folder, the branch ref and the worktree registration that creating the isolated worktree added to the
