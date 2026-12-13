--- /private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_phase5/evidence_README_reading_copy.md	2026-12-13 03:13:49
+++ /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/docs/m2_last_visit_support_arcs_evidence/README.md	2026-12-13 04:07:16
@@ -37,11 +37,13 @@
   with citations; the audit and its instruction record are unchanged.
 - A focused driver, `scripts/plateau_last_visit_support_arcs/` (five files): four made from the files of the
   previous Lean milestone's driver (`scripts/plateau_north_edge_history/`) by replacements, and the fifth, the
-  expected statements, printed by Lean; the verbatim record; the report; this folder.
+  expected statements, printed by Lean; the descriptive comment in the shell driver's header and in line 4 of
+  `TheoremStatements.lean` was replaced afterwards (item 9 below); the verbatim record; the report; this folder.
 - By the session's re-hashes of the worktree's 12,380 tracked files against the list taken before the work (the last
-  one before the staging: `orchestrator_checks/tracked_baseline_check_summary.txt`), no file that existed at the
-  baseline commit a3d09ee7 was changed. The comparison of the commit's tree with its parent can only be made after
-  the commit; it is the session's check after the commit and is not in this folder.
+  one before the staging: `orchestrator_checks/tracked_baseline_check_summary.txt`), each of those files had its
+  listed content at the time of each re-hash, and each status check of the worktree showed no tracked file modified.
+  That is what the re-hashes show; they are not a comparison of trees. The comparison of the commit's tree with its
+  parent can only be made after the commit; it is the session's check after the commit and is not in this folder.
 
 ## Sources and their hashes
 
@@ -155,17 +157,55 @@
     `record_run_writes_check_output_phase3_worktree.txt`); the re-hash of the 12,380 tracked files of the worktree
     (ended 01:59:43: 12,380 lines, each ending in `: OK`); the original checkout (item 1).
 13. **Phase 4: the report's first version and the subagent's staging tree (the subagent; message 02:11:25, hand-back
-    03:00:12).** In its scratch folder only. By the session's audit of its record: 143 tool calls, none that writes
-    into the worktree, none with lean or lake as a command word, no git mutation, no network command; one message
-    with two Edit calls (a breach of the one-call rule that the subagent logged itself). The text had 1,041 lines;
-    the staging tree 321 files.
+    03:00:12).** It wrote only under its scratch folder. By the session's audit of its record: 143 tool calls, none
+    that writes into the worktree, none with lean or lake as a command word, no git mutation, no network command;
+    one message with two Edit calls (a breach of the one-call rule that the subagent logged itself). By its logs,
+    the first run of its staging script stopped with status 1 before it copied anything and was run again; and by
+    its own audit of its log texts in Phase 5, 13 to 16 of its Phase 4 commands appended log text that names scratch
+    files without their absolute paths, where its Phase 4 self-check had counted none. The text had 1,041 lines; the
+    staging tree 321 files.
 14. **The session's review of the first version (2026-12-13, clock entry 03:08:58).** Its own citation check found
     all 108 tagged quotations in their sources once the 93 commission tags were shifted by 13 lines (the text gave
     lines of the commission where the brief prescribed lines of the record); its declaration-citation check and its
     mechanical text check passed; it read the whole text against the two modules, the audit's lines 64 to 68, 86 and
     102 and the inherited declarations the text cites. Twelve findings went back to the subagent, none on a proof
-    description or on a line reference of the two proof sections. The staging tree: 318 of 321 files identical to
-    their sources and the three logs prefixes of their grown sources; privacy counts 0 in each of six keys.
+    description; one corrects a line reference of the two proof sections (line 187 cited where the helper's
+    statement is at 186). The staging tree: 318 of 321 files identical to their sources and the three logs prefixes
+    of their grown sources; privacy counts 0 in each of six keys.
+15. **Phase 5: the report's second version, the subagent's reading of three texts of the session, its final staging
+    tree (the subagent; message 03:16:08, hand-back 03:55:14).** Brief: `process/briefs/brief_phase5.md`, with an
+    addendum to the session's figures. It wrote only under its scratch folder. By the session's audit of its record:
+    81 tool calls (Bash 28, Edit 25, Read 19, Write 8 and the hand-back), no message with more than one call, one
+    error-flagged result (a search that the shell refused, 03:22:59), none that writes into the worktree, none with
+    lean or lake as a command word, no git mutation, no network command, no Read under the session's review folders.
+    By its hand-back: all twelve findings applied; the text built three times, the first two builds replaced (the
+    first said that no command of the phase had failed, which was false; the second gave an incomplete account of
+    Phases 1, 4 and 5); one compaction of its context (logged 03:37:34), after which it re-read its rules and the
+    brief; its remarks on the session's three texts as text (`process/subagent_handback_phase5.txt`). The second
+    version has 1,070 lines; the final staging tree 418 files.
+16. **The session's checks of the second version and of the final staging tree; the remarks taken (2026-12-13).**
+    Its citation check found all 109 tagged quotations in the named lines of their sources (93 of the verbatim
+    record, 16 of repository files); its declaration-citation check found the name in the cited line for all 57
+    citations; its mechanical text check passed; the differences between the two versions, with the commission tags
+    set aside, are 22 hunks, each read against the twelve findings and the further changes that the fifth hand-back
+    lists. The staging tree: 415 of 418 files identical to their sources and the three logs prefixes of their grown
+    sources; the manifest matches 418 of 418; privacy counts 0 in each of six keys on the tree and on the text. The
+    second version is the report as placed. The subagent's remarks on the README, the nanoda README and the commit
+    message were taken, with two exceptions that item 32 of `process/my_failures.txt` names; the reading copies are
+    in `process/briefs/phase5/` and the texts here are the corrected ones. By the session's script over its last
+    copy of the subagent's record, none of the 789 tool calls up to the fifth hand-back names the original checkout
+    (`orchestrator_checks/extra_subagent_record_calls_naming_the_original_checkout_output.txt`). The session's
+    privacy counts on its own staged tree, taken once before this README was last regenerated (699 files): no path
+    or name of an untracked file of the original checkout and no agent id; eight strings shaped like an e-mail
+    address, all of them the two addresses of the commit message's standing trailer lines, in four files
+    (`process/commit_message.txt`, its template with keys, its reading copy under `process/briefs/phase5/`, and the
+    session's commit check `process/verify_commit_lvs.py`, which holds the expected trailers); and one match of the
+    pattern for a pasted-content tag, the regular expression in `process/extract_commission_lvs.py` that recognises
+    the tag and holds no id. The third read-only check of the original checkout (taken 04:01:31): HEAD, branch,
+    index and tracked files as before; the private baseline 1,514 files with the listed content and the same digest;
+    additional untracked files, by aggregate count only, 450. What follows this README is not in this folder: the
+    subagent's reading of the corrected texts, its check of the placed tree, the one `git add` and the one `git
+    commit`, and the session's check of the commit.
 
 ## The parts of this folder
 
@@ -181,7 +221,9 @@
 - `nanoda/`: the session's exporter and nanoda check, with its own README.
 - `subagent/`: the subagent's logs, builds, conformance files, inventories, driver development, controls and its
   files for the runs of record, among them the comparisons and the summaries (the runs' own records are the `_run`
-  folders above).
+  folders above); in `subagent/phase4/` and `subagent/phase5/` the two versions of the report with their drafts,
+  templates, build scripts, checks and lists of claims, the outputs of its first, stopped staging run, its audit of
+  its own log texts and the checks it made for its reading of the session's three texts.
 - `orchestrator_checks/`: the session's check scripts as they ran and their outputs.
 - `process/`: the session's clock, its failures list, the briefs as issued (`process/briefs/`), its messages to the
   subagent, the bodies of the subagent's hand-backs, the session's script audits of the subagent's record, the
@@ -191,8 +233,9 @@
 ## What the checks show, and their limits
 
 - **Compiled by the pinned Lean.** The two modules, with every private helper and generated auxiliary, were compiled
-  without error in the subagent's builds, in run 9 and in the session's isolated snapshot. That is the kernel check
-  of the four theorems as stated. It says nothing about whether their hypotheses hold anywhere.
+  without error in the subagent's builds of the final bytes, in run 9 and in the session's isolated snapshot (by the
+  subagent's failures list an earlier development compile of a scratch copy of `LastVisit.lean` had failed). That is
+  the kernel check of the four theorems as stated. It says nothing about whether their hypotheses hold anywhere.
 - **The focused driver** (`focused/`) audits the two modules' declarations by kernel identity, kind and defining
   module, their axiom dependencies and the four printed statements, with the rules of the accepted north-edge
   driver. A limit that one of the subagent's added controls shows: the checker's rule W9 accepts a PUBLIC generated
@@ -201,10 +244,12 @@
   fixed the statements and directed the work; it is not independent of the session, of Lean's elaborator or of the
   exporter, and it covers the 33 new constants with their dependency closure and nothing else.
 - **The conformance files** show that the commission's statements and its two contract propositions follow from the
-  four theorems and the accepted library, as Lean examples in files outside the library. They add no declaration.
+  four theorems and the accepted library, as Lean examples in files outside the library. They add no declaration to
+  the library (the subagent's file declares abbreviations of its own, for its examples only).
 - **The 49 inherited outputs** are byte-identical to the accepted ones: the accepted verifier and the seven
-  inherited focused drivers, unchanged, reproduce their outputs in the worktree with the new files present. This
-  shows nothing about the new theorems. The captured output of run 1 is NOT identical to the previous one; by the
+  inherited focused drivers, unchanged, reproduce their outputs with the new files present: the verifier in the
+  session's disposable checkout, the seven drivers run from the worktree into scratch destinations. This shows
+  nothing about the new theorems. The captured output of run 1 is NOT identical to the previous one; by the
   session's comparison the difference is in Lake's progress lines and in the position of 18 other lines.
 - **The checks of the original checkout** are read-only git queries and content hashing by the session. They show
   that HEAD, the branch, the index and the tracked files were as before at the three times named, and that the files
@@ -216,7 +261,7 @@
 
 ## Failures and deviations, by party
 
-- The session's own list: `process/my_failures.txt` (30 items, in order). Its decisions are in items A5, B2 to B4,
+- The session's own list: `process/my_failures.txt` (33 items, in order). Its decisions are in items A5, B2 to B4,
   D1, E3 and F3 of `process/briefs/session_figures_phase4.txt`: two modules in a new directory with two import
   paths, the last-visit condition as one hypothesis in B and C, the name `_huv` of an unused hypothesis of D, a new
   driver folder, the branch ref and the worktree registration that creating the isolated worktree added to the
