--- /private/tmp/claude-501/s/287161708042/scratchpad/lvs_stage_4/place/docs/m2_last_visit_support_arcs_evidence/nanoda/README.md	2026-12-13 04:48:17
+++ /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/docs/m2_last_visit_support_arcs_evidence/nanoda/README.md	2026-12-13 05:06:24
@@ -15,10 +15,15 @@
   documentation block; the one-line documentation comment at line 114); `LastVisit.lean` is byte-identical in the
   two snapshots. The two runs' exports have the same sha256.
 
-Every figure below is the run of record's, and the files of this folder other than the development run's output are
-its files. Each step started after the exit of the one before it. The development run lay between the subagent's
-first hand-back call (stamped 2026-12-13T00:44:17.676Z in the session's copy of the subagent's record) and the
-session's next message to it (2026-12-13T00:51:37.991Z). The run of record lay between the subagent's second
+The figures below are the run of record's, except where a sentence names the development run or a comparison that
+the session made afterwards. The files under `configs/`, `controls/`, `coverage/`, `logs/` and `manifests/` are the
+run of record's: the session's staging tool (`../process/stage_nanoda_lvs.py`) copied them from that run's
+workspace, some of them under a name with an inert ending, except two that it wrote itself from files of that
+workspace: the joined module build logs (`logs/module-build-logs.txt`) and the digests of the export and the
+fixtures (`manifests/exports_and_fixtures.sha256`). The section Files at the end says what `scripts/` and
+`step_outputs/` hold. Each step started after the exit of the one before it. The development run lay between the
+subagent's first hand-back call (stamped 2026-12-13T00:44:17.676Z in the session's copy of the subagent's record)
+and the session's next message to it (2026-12-13T00:51:37.991Z). The run of record lay between the subagent's second
 hand-back call (2026-12-13T01:09:52.477Z) and the session's next message to it (2026-12-13T01:15:46.225Z). That copy
 holds no tool call of the subagent between either pair of stamps. Another party's builds shared the machine during
 the round: durations say nothing about the proofs.
@@ -103,7 +108,7 @@
   with the worktree (`scripts/snapshot_vs_worktree_lvs.py`) several times. Two of its outputs are kept here: the one
   taken after the run of record (2026-12-13 01:15:58 GMT,
   `step_outputs/snapshot_vs_worktree_output_after_the_run_of_record.txt`) and the last one, taken before the files
-  of this milestone were last staged for placement (2026-12-13 04:47:39 GMT,
+  of this milestone were last staged for placement (2026-12-13 05:05:09 GMT,
   `step_outputs/snapshot_vs_worktree_output_before_staging.txt`). In both: 191 manifest lines, 191 snapshot files
   with the manifest's digest, 191 equal to the worktree's file of the same path; 189 of the paths are tracked at the
   baseline commit and each of the 189 equals its blob there; the 2 others are the two new modules.
