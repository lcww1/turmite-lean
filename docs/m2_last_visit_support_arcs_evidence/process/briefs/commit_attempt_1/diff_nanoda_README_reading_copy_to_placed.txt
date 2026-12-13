--- /private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_phase5/nanoda_README_reading_copy.md	2026-12-13 03:13:49
+++ /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/docs/m2_last_visit_support_arcs_evidence/nanoda/README.md	2026-12-13 04:07:16
@@ -7,20 +7,21 @@
 
 - a development run from 2026-12-13 00:45:17 GMT to 2026-12-13 00:50:06 GMT, on the two modules as the subagent
   first handed them back (`step_outputs/s01_to_s08_first_run_on_the_bytes_of_handback_1_output.txt`);
-- THE RUN OF RECORD from 2026-12-13 01:10:39 GMT to 2026-12-13 01:15:29 GMT, on the final bytes, which are the
-  committed ones (`step_outputs/s01_to_s08_run_of_record_output.txt`). Between the two runs the subagent corrected
-  two documentation citations in `SupportArcs.lean`: the session's diff of the two snapshots of that file shows two
+- THE RUN OF RECORD from 2026-12-13 01:10:39 GMT to 2026-12-13 01:15:29 GMT, on the final bytes of the two modules
+  (their digests are in `../orchestrator_checks/frozen_eight.sha256`)
+  (`step_outputs/s01_to_s08_run_of_record_output.txt`). Between the two runs the subagent corrected two
+  documentation citations in `SupportArcs.lean`: the session's diff of the two snapshots of that file shows two
   changed hunks and no added or deleted one, both inside comments (lines 83 to 86 of the module's opening
   documentation block; the one-line documentation comment at line 114); `LastVisit.lean` is byte-identical in the
   two snapshots. The two runs' exports have the same sha256.
 
 Every figure below is the run of record's, and the files of this folder other than the development run's output are
 its files. Each step started after the exit of the one before it. The development run lay between the subagent's
-first hand-back call (stamped 2026-12-13T00:44:17Z in the session's copy of the subagent's record) and the session's
-next message to it (2026-12-13T00:51:37Z). The run of record lay between the subagent's second hand-back call
-(2026-12-13T01:09:52Z) and the session's next message to it (2026-12-13T01:15:46Z). That copy holds no tool call of
-the subagent between either pair of stamps. Another party's builds shared the machine during the round: durations
-say nothing about the proofs.
+first hand-back call (stamped 2026-12-13T00:44:17.676Z in the session's copy of the subagent's record) and the
+session's next message to it (2026-12-13T00:51:37.991Z). The run of record lay between the subagent's second
+hand-back call (2026-12-13T01:09:52.477Z) and the session's next message to it (2026-12-13T01:15:46.225Z). That copy
+holds no tool call of the subagent between either pair of stamps. Another party's builds shared the machine during
+the round: durations say nothing about the proofs.
 
 The checker is independent of Lean's own kernel in implementation (nanoda, a separate checker, fed by a separate
 exporter); the check is NOT independent of this session, which also fixed the statements and directed the work, nor
@@ -90,10 +91,10 @@
   same set, with the same kind and the same defining module for each of the 33
   (`step_outputs/inventory_compare_output_handback_1.txt`). On the final bytes, the run of record's inventory and
   the subagent's own inventory rerun after its documentation correction (`../subagent/phase2/inventory_out_3.txt`,
-  of the same size and sha256 as its first) hold 33 kernel names each: the same set, with the same kind and the same
-  defining module for each of the 33 (`step_outputs/inventory_compare_output_record.txt`). By module and kind of
-  name: `LastVisit` 3 public declared, 6 private declared, 6 private generated; `SupportArcs` 1 public declared, 9
-  private declared, 8 private generated.
+  of the same size and sha256 as `../subagent/phase1/inventory_out_2.txt`) hold 33 kernel names each: the same set,
+  with the same kind and the same defining module for each of the 33
+  (`step_outputs/inventory_compare_output_record.txt`). By module and kind of name: `LastVisit` 3 public declared, 6
+  private declared, 6 private generated; `SupportArcs` 1 public declared, 9 private declared, 8 private generated.
 - **Sources.** The check built a snapshot of 191 source files: the two new modules and their import closure inside
   `TurmiteLean` (`manifests/snapshot.sha256`); 191 modules were compiled afresh (191 objects). The two snapshot
   files of this milestone: `LastVisit.lean`, sha256
@@ -101,7 +102,7 @@
   `43a31aaea0f973c5846a90d5dd1991f17ee547a7fe4b6ddd6ede2fe55d9cbe33`. The session compared the snapshot with the
   worktree twice (`scripts/snapshot_vs_worktree_lvs.py`): after the run of record (2026-12-13 01:15:58 GMT,
   `step_outputs/snapshot_vs_worktree_output_after_the_run_of_record.txt`) and before the files of this milestone
-  were staged for placement (2026-12-13 02:15:23 GMT,
+  were staged for placement (2026-12-13 04:06:11 GMT,
   `step_outputs/snapshot_vs_worktree_output_before_staging.txt`). Both times: 191 manifest lines, 191 snapshot files
   with the manifest's digest, 191 equal to the worktree's file of the same path; 189 of the paths are tracked at the
   baseline commit and each of the 189 equals its blob there; the 2 others are the two new modules.
@@ -125,5 +126,7 @@
 `configs/` the checker configurations; `controls/results.json` the control results; `coverage/` the inventories,
 roots, records and defining-module tables; `logs/` each step's log and the joined module build logs; `manifests/`
 the digests of the snapshot, the compiled objects, the tools, the export and the fixtures; `scripts/` the eleven
-chain scripts as run for the run of record, their adapter, the runner, the inventory comparison and this README's
-generator; `step_outputs/` the two captured chain outputs and the comparison outputs.
\ No newline at end of file
+files of the chain as run for the run of record (the eight step scripts `s01` to `s08`, the module `common.py` that
+they share and the two Lean programs that the steps run), their adapter, the runner, the inventory comparison, the
+comparison of the snapshot with the worktree, and this README's generator with the generator of its values;
+`step_outputs/` the two captured chain outputs, the comparison outputs and the values file of this README.
\ No newline at end of file
