--- /private/tmp/claude-501/s/287161708042/scratchpad/review_ssc/evidence_README_v4.md	2026-12-07 04:16:07
+++ /private/tmp/claude-501/s/287161708042/scratchpad/review_ssc/evidence_README_v5.md	2026-12-08 22:42:09
@@ -8,7 +8,7 @@
 Fable 5.2). It is the evidence manifest in words: the sources and their hashes, the commands that were run and their
 results, who made each part, and what the checks do and do not show. `MANIFEST.sha256` beside it lists every file of
 the milestone except itself: sha256, size in bytes, repository-relative path. Times are GMT: a time from 22:43 to
-23:59 is of 2026-12-06, a time from 00:00 on is of 2026-12-07.
+23:59 is of 2026-12-06, a time from 00:00 on is of 2026-12-07. A time of 2026-12-08 is written with its date.
 
 ## What the milestone adds
 
@@ -208,7 +208,9 @@
 
 ## Who did what
 
-- **The author** issued the commission as one pasted text.
+- **The author** issued the commission as one pasted text. A usage limit stopped the session when the subagent's
+  hand-back of Phase 6c arrived (04:22:47); the author's typed word "continue" started it again (22:40:04 on
+  2026-12-08). By the two records neither the session nor the subagent made a tool call in between.
 - **The subagent** (Claude Opus 5.5, one agent for the whole milestone, briefed phase by phase) wrote the two
   modules, the five driver files and the report, ran the builds, the driver's development run and controls, the
   five runs of items 1 to 5 and the build of item 6, and read the session's texts. Its files are under `subagent/`
@@ -294,9 +296,9 @@
   unchanged since the second version, the differences between the versions and the texts of the earlier versions).
   Its readings of the session's texts are not files of their own: they are in its hand-backs under `process/`.
   By its hand-back of Phase 6b, its name checks of `phase5/` and `phase6/` counted a name written without its
-  folder as placed without testing it and tested no name of the commit message; its name check of Phase 6b,
-  whose output is not placed, has neither gap and found no name that is not provided. The session's own check of
-  the names in this README is `orchestrator_checks/readme_paths_check_output.txt`.
+  folder as placed without testing it and tested no name of the commit message; its name check of Phase 6b, of
+  which neither the script nor the output is placed, has neither gap and found no name that is not provided. The
+  session's own check of the names in this README is `orchestrator_checks/readme_paths_check_output.txt`.
 
 ## What the checks show, and their limits
 
@@ -403,9 +405,9 @@
   reading of Phase 5 showed four false sentences and fourteen inexact ones in the first versions of this README and
   of the commit message, all corrected before the placement (item 28); and its reading of Phase 6 had fifteen
   findings on the second versions and on the texts beside them, one of them material: the session's listing of
-  what it places left out files that this README cites (item 33). Its later readings, of changed passages only,
-  are in its hand-backs from Phase 6b on; the first had one finding, on the session's review of the report's
-  third version (item 36). The session's decisions on every finding of these readings are in
+  what it places left out files that this README cites (item 33). The subagent's later readings, of changed
+  passages only, are in its hand-backs from Phase 6b on; the first had one finding, on the session's review of the
+  report's third version (item 36). The session's decisions on every finding of these readings are in
   `process/session_decisions_on_readings.txt`.
 - **Decisions of the session that the commission's text does not settle:** the two modules in one new sibling
   directory and the names of the two theorems; that the second theorem keeps the hypothesis `u < v` (item 1 of the
