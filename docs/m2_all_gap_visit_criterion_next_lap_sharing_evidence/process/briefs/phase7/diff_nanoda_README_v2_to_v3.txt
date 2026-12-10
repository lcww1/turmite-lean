--- /private/tmp/claude-501/s/287161708042/scratchpad/agv_inputs_phase6/nanoda_README_v2.md	2026-12-10 02:12:35
+++ /private/tmp/claude-501/s/287161708042/scratchpad/review_agv/nanoda_README_v3.md	2026-12-10 03:01:16
@@ -161,10 +161,11 @@
 absolute paths of the machine on which the check ran (the repository, the session's scratch workspace, the review
 directory, the toolchain directory): 25 of its 89 files as staged in a trial of 2026-12-10 — the six of `configs/`,
 ten of `logs/`, `manifests/tools.sha256`, five of `scripts/` and three of `step_outputs/`. They are kept as the run
-wrote them. The session's privacy counts (the names of the author's untracked files and entries, the subagent's
-agent id, strings shaped like an e-mail address, pasted-content tags) were taken on that trial tree: none of the
-six classes occurs (`../orchestrator_checks/privacy_counts_nanoda_trial_output.txt`); an absolute path is not one
-of those classes. All are pinned against the manifests
+wrote them. The session's privacy counts were taken on that trial tree in six classes (exact paths of the
+author's untracked files; exact names of the author's untracked entries; paths under a directory entry of the
+author's; the subagent's agent id; strings shaped like an e-mail address; pasted-content tags that carry an id):
+none of the six occurs (`../orchestrator_checks/privacy_counts_nanoda_trial_output.txt`); an absolute path is not
+one of those classes. All are pinned against the manifests
 COMMITTED in this repository (`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/`):
 lean4export `17da1e16…`, nanoda_bin `44ec7b3f…`, the pinned `lean` `1b370cfc…`, the comparator (the review
 directory's `scripts/Compare.lean`, `63a85ba0…`; pinned by digest, not placed here), the three control fixtures;
