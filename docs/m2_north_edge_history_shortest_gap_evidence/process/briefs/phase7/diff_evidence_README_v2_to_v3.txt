--- /private/tmp/claude-501/s/287161708042/scratchpad/review_neh/evidence_README_v2.md	2026-12-11 02:04:24
+++ /private/tmp/claude-501/s/287161708042/scratchpad/review_neh/evidence_README_v3.md	2026-12-11 02:50:39
@@ -57,7 +57,8 @@
 of the session's kernel check has the same digest before and after the edits), and the five driver files at 23:25:57
 (four of them) and 23:26:52 (the expected statements), in its second phase; the verbatim record at 22:24:58. The
 session wrote the digests of the eight files at 23:38:46 and re-hashed the files against them at
-2026-12-11 00:05:51, 2026-12-11 00:18:37, 2026-12-11 00:57:08, 2026-12-11 01:21:13 and 2026-12-11 01:47:59:
+2026-12-11 00:05:51, 2026-12-11 00:18:37, 2026-12-11 00:57:08, 2026-12-11 01:21:13, 2026-12-11 01:47:59 and 2026-12-11
+02:40:53:
 unchanged each time (the calls: `orchestrator_checks/my_frozen_rehashes_output.txt`; the outputs of those that wrote
 to a file: `orchestrator_checks/frozen_eight_rehash_outputs.txt`).
 
@@ -69,8 +70,8 @@
 `orchestrator_checks/subagent_process_command_lines_output.txt` (their starts and ends:
 `orchestrator_checks/subagent_process_commands_output.txt`). The session's own starts of Lean, Lake, the exporter,
 nanoda and the comparison of compiled module files are listed in `orchestrator_checks/my_process_commands_output.txt`
-(11 calls), and `orchestrator_checks/cross_overlap_output.txt` sets them beside the subagent's working windows, each
-from a message of the session to the subagent's last tool call before the next message: none of the 11 calls
+(12 calls), and `orchestrator_checks/cross_overlap_output.txt` sets them beside the subagent's working windows, each
+from a message of the session to the subagent's last tool call before the next message: none of the 12 calls
 intersects a window, a background run being taken to its completion notice. By the session's listing of its own record
 (`orchestrator_checks/my_closed_modules_and_writes_output.txt`), no Write or Edit call of the session has a path
 inside the repository and no Read call of the session names a closed module; the listing prints the session's Bash
@@ -177,6 +178,19 @@
     `orchestrator_checks/conform_corrections_orch.lean.txt` and `conform_corrections_more_orch.lean.txt` are the
     corrected files; the versions as first elaborated are `conform_corrections_orch_as_first_elaborated.lean.txt` and
     `conform_corrections_more_orch_as_first_elaborated.lean.txt`.
+16. **The report's third version, the subagent's re-reading of the session's changed texts and its third staging tree
+    (the subagent, Phase 6; message 2026-12-11 02:12:33, hand-back 2026-12-11 02:39:52).** The session's checks of the
+    third version by script (`orchestrator_checks/main_text_check_output_v3.txt`, `cite_check_output_v3.txt`,
+    `decl_cite_check_output_v3.txt`) and its findings (`process/briefs/phase7/session_review_of_main_text_v3.txt`); by
+    its hand-back (`process/subagent_handback_phase6.txt`) the subagent found its 21 findings resolved and made two
+    new ones, both on the commit message, and a remark on one comment sentence; the session's decisions on these are
+    in the same review file; the session's check of the third staging tree:
+    `orchestrator_checks/check_subagent_stage_3_output.txt`.
+17. **One more comment sentence of the session's second example file corrected and the file elaborated again (the
+    session; 2026-12-11 02:42:34 to 02:42:37, exit 0, no output).** After the subagent's remark in its sixth
+    hand-back; by the session's script the text outside the doc comments is unchanged.
+    `orchestrator_checks/conform_corrections_more_orch.lean.txt` is the file after this correction; the file as issued
+    with Phase 6 is `process/briefs/phase6/conform_corrections_more_orch.lean.txt`.
 
 ## The parts of this folder
 
@@ -192,17 +206,19 @@
 - `nanoda/`: the session's exporter and nanoda check, with its own README.
 - `subagent/`: the subagent's logs, builds, conformance files, inventories, driver development, controls and its
   files for the runs of record, among them the freshness checks, the comparisons and the summaries (the runs' own
-  records are the `_run` folders above); `subagent/phase4/` and `subagent/phase5/` hold its checks and its gathering
-  and staging scripts of those phases, and `subagent/report/` the files that show how the report was built.
+  records are the `_run` folders above); `subagent/phase4/`, `subagent/phase5/` and `subagent/phase6/` hold its checks
+  and its gathering and staging scripts of those phases, and `subagent/report/` the files that show how the report was
+  built.
 - `orchestrator_checks/`: the session's check scripts as they ran and their outputs.
 - `process/`: the session's clock, its failures list, the briefs as issued (`process/briefs/`), its messages to the
   subagent, the bodies of the subagent's hand-backs, the session's script audits of the subagent's record, the
   commit message as drafted before the commit, the staging tools, and, in `process/subagent_staging/`, byte
   copies of the map, the manifest and the left-out list of the subagent's last staging tree. The folders
-  `process/briefs/phase5/` and `process/briefs/phase6/` hold the input files of those phases as issued, so some
-  files lie in this folder twice: the two example files as first elaborated (issued with Phase 5) and as corrected
-  (issued with Phase 6) are also in `orchestrator_checks/`, and each version of the session's texts that a phase
-  issued is kept there beside the final one.
+  `process/briefs/phase5/`, `process/briefs/phase6/` and `process/briefs/phase7/` hold the input files of those phases
+  as issued, so some files lie in this folder twice: the two example files as first elaborated (issued with Phase 5)
+  are also in `orchestrator_checks/`, as are the corrected files (the first as issued with Phase 6, the second as
+  issued with Phase 7; the second as issued with Phase 6 lies only in `process/briefs/phase6/`), and each version of
+  the session's texts that a phase issued is kept there beside the final one.
 
 ## What the checks show, and their limits
 
@@ -231,19 +247,27 @@
   the curve of the north side (the audit cites a step that lies inside the proof of the public
   `topRight_cell_south_support_side` and applies a private helper; no public statement of the library states the
   pairing; two of the examples name the east neighbour, for the corner argument and for its coordinates only); and
-  whether the remaining necessary conditions are sufficient. The comments of the two example files were corrected
-  in three passages after the subagent's reading, their statements and proofs unchanged, and both files were
-  elaborated again; the versions as first elaborated lie beside them (`process/my_failures.txt`, items 12 and 17).
-- Inherited proofs. Neither party verified an inherited proof by reading. Both displayed parts of inherited files.
-  The session's commands name 27 line ranges of inherited library files, 294 lines in all; two of the 27 name a
-  path that does not exist (typed from a guess) and displayed nothing. The other 25 hold statements and, in some,
-  proof lines: among them lines 120 to 150 of `TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean` (a
-  private helper with its proof) and lines 396 to 410 of
-  `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean`
-  (`orchestrator_checks/my_inherited_displays_output.txt` and `my_inherited_displays_structure_output.txt`, with the
-  tool's limits). The session also read both new modules in full; two private helpers of `ColumnHistory.lean` are
-  the text of two private helpers of the accepted `SouthSide.lean`, statement and proof
-  (`orchestrator_checks/source_compare_output.txt`).
+  whether the remaining necessary conditions are sufficient. The comments of the two example files were corrected in
+  three passages after the subagent's reading and in a fourth, of the second file, after its remark on the corrected
+  files; statements and proofs are unchanged, and the files were elaborated again after each correction; the versions
+  as first elaborated lie beside them (`process/my_failures.txt`, items 12, 17 and 19).
+- Inherited proofs. Neither party verified an inherited proof by reading. Both displayed parts of inherited files. The
+  session's commands displayed line ranges of inherited library files that hold statements and, in some, proof lines:
+  among them lines 84 to 122 of `TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean`, which hold the private
+  helpers that the commission names (its lines 89 to 118) with their proofs, lines 120 to 150 of the same file (a
+  private helper with its proof), and lines 257 to 345 and 396 to 410 of
+  `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean`. Two listings of the session's own record give
+  them. `orchestrator_checks/my_inherited_displays_output.txt`, with `my_inherited_displays_structure_output.txt`,
+  names 32 ranges in the spellings of a path that the tool reads; two of the 32 name a path that does not exist (typed
+  from a guess) and displayed nothing. `orchestrator_checks/my_inherited_displays_supplement_output.txt` prints every
+  `sed -n` or `awk` display fragment of the session's commands whose file argument can be a library file: 72 fragments
+  in 34 commands, of which 2 are on a new module by their argument, 9 on the session's scratch files and 61, in 27
+  commands, unmarked. Each of the 32 ranges of the first listing lies in one of the 61 fragments (a fragment can hold
+  several ranges; checked by script), and some of the 61 are on files outside the library or on a new module through a
+  variable, as the assignment lines printed with them show. The session did not count the displayed lines. Its figures
+  and this README's second version understated these displays (`process/my_failures.txt`, item 20). The session also
+  read both new modules in full; two private helpers of `ColumnHistory.lean` are the text of two private helpers of
+  the accepted `SouthSide.lean`, statement and proof (`orchestrator_checks/source_compare_output.txt`).
   By the session's listing of the subagent's record (`orchestrator_checks/subagent_inherited_reads_output.txt`), 41
   Read calls of the subagent name 24 inherited library files, 5 of the calls without a line range (`History.lean`,
   `IntervalVisits.lean`, `Symbols.lean`, `VisitFlux.lean` and `VisitFluxHistory.lean` of `TurmiteLean/Parity/`); by
@@ -277,7 +301,7 @@
 
 ## Failures and deviations, by party
 
-- The session's own list: `process/my_failures.txt` (17 items, in order). Its design decisions are
+- The session's own list: `process/my_failures.txt` (21 items, in order). Its design decisions are
   item B2 of `process/briefs/session_figures_phase4.txt` (among them: two modules in a new directory, a new driver
   folder, the disposable checkout as a clone with a copied build directory, the documentation edits and the nanoda
   chain run twice, and the examples for the two corrections as scratch examples).
