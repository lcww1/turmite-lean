--- /private/tmp/claude-501/s/287161708042/scratchpad/lvs_stage_3/place/docs/m2_last_visit_support_arcs_evidence/nanoda/README.md	2026-12-13 04:32:53
+++ /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/docs/m2_last_visit_support_arcs_evidence/nanoda/README.md	2026-12-13 04:48:34
@@ -99,11 +99,12 @@
   `TurmiteLean` (`manifests/snapshot.sha256`); 191 modules were compiled afresh (191 objects). The two snapshot
   files of this milestone: `LastVisit.lean`, sha256
   `c049bbe4db88ad0778b0199a0bea2bc3422e2339517ec0d0900db92f9c51436c`; `SupportArcs.lean`, sha256
-  `43a31aaea0f973c5846a90d5dd1991f17ee547a7fe4b6ddd6ede2fe55d9cbe33`. The session compared the snapshot with the
-  worktree twice (`scripts/snapshot_vs_worktree_lvs.py`): after the run of record (2026-12-13 01:15:58 GMT,
-  `step_outputs/snapshot_vs_worktree_output_after_the_run_of_record.txt`) and before the files of this milestone
-  were staged for placement (2026-12-13 04:31:51 GMT,
-  `step_outputs/snapshot_vs_worktree_output_before_staging.txt`). Both times: 191 manifest lines, 191 snapshot files
+  `43a31aaea0f973c5846a90d5dd1991f17ee547a7fe4b6ddd6ede2fe55d9cbe33`. The session ran its comparison of the snapshot
+  with the worktree (`scripts/snapshot_vs_worktree_lvs.py`) several times. Two of its outputs are kept here: the one
+  taken after the run of record (2026-12-13 01:15:58 GMT,
+  `step_outputs/snapshot_vs_worktree_output_after_the_run_of_record.txt`) and the last one, taken before the files
+  of this milestone were last staged for placement (2026-12-13 04:47:39 GMT,
+  `step_outputs/snapshot_vs_worktree_output_before_staging.txt`). In both: 191 manifest lines, 191 snapshot files
   with the manifest's digest, 191 equal to the worktree's file of the same path; 189 of the paths are tracked at the
   baseline commit and each of the 189 equals its blob there; the 2 others are the two new modules.
 - **Export hash.** 27,346,880 bytes, 498,780 lines, 469,155 expression records, sha256
