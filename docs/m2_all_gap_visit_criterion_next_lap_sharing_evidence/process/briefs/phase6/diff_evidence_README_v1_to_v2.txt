--- /private/tmp/claude-501/s/287161708042/scratchpad/agv_inputs_phase5/evidence_README_v1.md	2026-12-10 01:31:51
+++ /private/tmp/claude-501/s/287161708042/scratchpad/review_agv/evidence_README_v2.md	2026-12-10 02:13:44
@@ -20,8 +20,11 @@
   statements is `focused/plateau_all_gap_sharing_theorem_statements.txt`.
 - Both theorems are CONDITIONAL on their hypotheses. Nothing in this folder shows that a pair of returns with those
   hypotheses exists, nor that either side of the equivalence, or the premise of the implication, holds at any pair.
-- A focused driver, `scripts/plateau_all_gap_sharing/` (five files), made from the driver of the previous Lean
-  milestone by replacements; the verbatim record; the report; this folder.
+- Open and deferred, in the commission's words: "Proving Visit(c) for every strict-gap pair remains an open problem
+  outside this commission." and "Defer base-anchor and terminal reachability audits."
+- A focused driver, `scripts/plateau_all_gap_sharing/` (five files): four made from the files of the previous Lean
+  milestone's driver by replacements, and the fifth, the expected statements, printed by Lean; the verbatim record;
+  the report; this folder.
 - No file that existed at the baseline commit 0a9680af was changed. The comparison of the commit's tree with its
   parent can only be made after the commit; it is the session's check after the commit and is not in this folder.
 
@@ -41,7 +44,8 @@
 The two modules were last modified at 23:05:53 (`VisitCriterion.lean`) and 23:10:39 (`NextLapSharing.lean`), in the
 subagent's first phase, and the five driver files at 23:34:56 (four of them) and 23:35:14 (the expected statements),
 in its second; the verbatim record at 22:44:52. The session re-hashed the seven source and driver files against the
-digests of its Phase 3 brief at 2026-12-10 00:11:36 and at 2026-12-10 01:25:31: unchanged each time.
+digests of its Phase 3 brief at 2026-12-10 00:11:36, at
+2026-12-10 01:25:31 and at 2026-12-10 02:04:51: unchanged each time.
 
 ## Commands and results, in the order of the work
 
@@ -51,7 +55,8 @@
    commands; three baseline lists (11,095 tracked files; 10,354 tracked files in 115 evidence and archive
    directories; the author's 1,514 untracked files, whose list is not placed:
    `orchestrator_checks/untracked_list_digest.txt` gives its count and digest); the branch; the verbatim record.
-   `orchestrator_checks/check_before_launch_output.txt`.
+   `orchestrator_checks/check_before_launch_output.txt`. The version line of the installed toolchain is the
+   subagent's (`lake env lean --version` in its step 0: `subagent/logs/steps_log.txt`, lines 13 and 14).
 2. **The two statements fixed before the brief (the session, 22:45:56 to 22:46:00).** Two propositions under
    `#check`, nothing proved: `orchestrator_checks/targets_fixed.lean.txt`, `targets_fixed_out.txt`. The session's
    contract examples were written and pre-checked against the fixed statements as hypotheses before the subagent was
@@ -89,7 +94,9 @@
    `make_checkout_output.txt`): a local clone at the baseline with the eight new files copied in and a COPY of the
    repository's build directory. In all seven runs and in the build Lake compiled nothing: every Lake job was a
    replay of build products that existed before (`orchestrator_checks/record_run_writes_check_output_*.txt`); the
-   fresh compilations in the runs are the scripts' own `lake env lean` calls.
+   fresh compilations in the runs are the scripts' own `lake env lean` calls. The eight command lines as the
+   subagent submitted them are listed, from the session's copy of its record, in
+   `orchestrator_checks/runs_of_record_commands_output.txt`.
 8. **Comparisons with the baseline (the subagent and, separately, the session at 23:59:42).** The fourteen outputs
    of run 1 and the five outputs of each of runs 2 to 6 — 39 files — are identical to their blobs at 0a9680af under
    `docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence/` (its root, `focused_f2_f3/`,
@@ -106,6 +113,13 @@
     report, its review of the first version and the addendum to its figures:
     `process/briefs/session_figures_phase4.txt`, `process/briefs/phase5/session_review_of_main_text_v1.txt`,
     `process/briefs/phase5/session_figures_addendum_1.txt`.
+11. **The report's second version and the first cross-reading (the subagent, Phase 5; message 2026-12-10 01:32:36,
+    hand-back 2026-12-10 01:55:04).** The second version of the report; the subagent's adversarial reading of the
+    session's four texts, whose 20 findings are in its hand-back (`process/subagent_handback_phase5.txt`) and whose
+    answers are `process/briefs/phase6/session_decisions_on_reading_1.txt`; its second staging tree; nothing placed.
+    The session's review of the second version and the second addendum to its figures:
+    `process/briefs/phase6/session_review_of_main_text_v2.txt`,
+    `process/briefs/phase6/session_figures_addendum_2.txt`.
 
 ## The parts of this folder
 
@@ -118,12 +132,15 @@
 - `focused/` and `focused_run/`: the same for the NEW driver — the focused evidence of the two new theorems.
 - `repository_build_run/`: the repository build of record.
 - `nanoda/`: the session's exporter and nanoda check, with its own README.
-- `subagent/`: the subagent's logs, builds, conformance files, inventories, driver development, controls and its
-  records of the runs of record, and its files of the report phases (`subagent/phase4/` and after).
+- `subagent/`: the subagent's logs, builds, conformance files, inventories, driver development, controls and, in
+  `subagent/runs_of_record/`, its freshness check, comparisons, summaries and comparison script for the runs of
+  record (the runs' own records are the `_run` folders above),
+  and its files of the report phases (`subagent/phase4/`, `subagent/report/`, `subagent/phase5/` and after).
 - `orchestrator_checks/`: the session's check scripts as they ran and their outputs.
 - `process/`: the session's clock, its failures list, the briefs as issued (`process/briefs/`), its messages to the
   subagent, the bodies of the subagent's hand-backs, the session's script audits of the subagent's record, the
-  commit message as drafted before the commit, and the staging tools.
+  commit message as drafted before the commit, the staging tools, and, in `process/subagent_staging/`, byte
+  copies of the map, the manifest and the left-out list of the subagent's last staging tree.
 
 ## What the checks show, and their limits
 
@@ -138,16 +155,37 @@
   session's sample that did not behave as wanted (a public theorem of a target's short name inside a nested
   namespace; a table row that names the other new module for a public target; a second public theorem with a
   target's short name in the other module) are limits of the model's code, unchanged here.
-- Nobody re-read the proofs of the inherited theorems. The independent review that the commission cites was seen by
-  neither party. The session's remark on its example C14 (that its hypothesis cannot hold) is a paper reading, not
-  checked in Lean.
-- No `#eval` and no `#reduce` was run; the session's searches for such lines are
-  `orchestrator_checks/no_eval_check_output.txt` and `no_eval_check_before_placement_output.txt` (three scratch
-  inputs of the session's Python text scan hold such a line as a test case and were elaborated by nothing).
+- Inherited proofs. Neither party verified an inherited proof by reading. Both read some. The subagent read the
+  accepted `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean` whole in its first phase
+  (`subagent/logs/steps_log.txt`, line 22) and copied six private helpers from it. The session displayed lines 126
+  to 260 of that file (the six helpers and the private lemma, statements and proofs) at 22:45:10, before the first
+  brief, parts of them again at 22:54:56, 23:23:12, 23:32:28 and 2026-12-10 01:22:41, and, with statements it
+  looked up, lines 250 to 285 of `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` (22:47:27) and lines
+  28 to 46 and 88 to 97 of `TurmiteLean/Parity/Companions.lean` (22:50:50), ranges that hold proof lines too
+  (`orchestrator_checks/my_inherited_displays_output.txt` and `my_inherited_displays_structure_output.txt`). The
+  session's figures said until their second addendum that it had read none (`process/my_failures.txt`, item 20).
+  Mechanically, the inherited proofs in the import closure of the new modules were checked anew by the session's
+  fresh build of its 185-module snapshot and by nanoda (`nanoda/README.md`), and the scripts' own `lake env lean`
+  calls in the runs of record compiled further files anew: 258 `Compiled` lines in run 1, and in run 6 the two
+  modules of the accepted directory `TurmiteLean/Highways/PlateauFirstContactVisitCount/`, which lie outside that
+  closure.
+- The independent review that the commission cites was seen by neither party. The session's remark on its example
+  C14 (that its hypothesis cannot hold) is a paper reading, not checked in Lean.
+- `#eval` and `#reduce`. The session's searches (`orchestrator_checks/no_eval_check_output.txt` and
+  `no_eval_check_before_placement_output.txt`) cover the four new Lean files of the repository, the files ending
+  in `.lean` under the scratch folders that the outputs name, and the scripts of those folders. They found no
+  such line in a Lean file, except in three scratch inputs of the session's Python text scan, which hold one as a
+  test case and were elaborated by nothing. They do not cover the nanoda snapshot and the disposable checkout,
+  which hold copies of tracked sources and of the new files. Of the inherited files, the 30 tracked `.lean` files
+  under `scripts/`, the drivers' own Lean files among them, hold no such line
+  (`orchestrator_checks/scripts_lean_no_eval_output.txt`); the library's inherited sources were searched by
+  neither party in this milestone. By its own account the session ran no `#eval` and no `#reduce` (the Lean
+  files it elaborated lie in the folders searched); for the subagent's scans and conduct see the report's
+  section 9.
 
 ## Failures and deviations, by party
 
-- The session's own list: `process/my_failures.txt` (19 items, in order, three of them decisions or
+- The session's own list: `process/my_failures.txt` (23 items, in order, three of them decisions or
   facts to disclose). Its design decisions are item B2 of `process/briefs/session_figures_phase4.txt`.
 - The subagent's own logs of its failures and breaches are under `subagent/`; the report's section 9 gives them with
   counts, and the bodies of its hand-backs are `process/subagent_handback_phase*.txt`.
