--- /private/tmp/claude-501/s/287161708042/scratchpad/agv_inputs_phase5/nanoda_README.md	2026-12-10 01:30:55
+++ /private/tmp/claude-501/s/287161708042/scratchpad/review_agv/nanoda_README_v2.md	2026-12-10 02:10:01
@@ -157,7 +157,14 @@
 script of the reviewed audit directory: that sentence does not hold for the comparator). The two reviewed
 executables and the comparator were executed in place from the author's review directory
 `…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/`; the pinned `lean` was executed from the elan toolchain
-directory of `leanprover/lean4:v4.34.1` (`scripts/common.py` holds the paths). All are pinned against the manifests
+directory of `leanprover/lean4:v4.34.1` (`scripts/common.py` holds the paths). Files of this folder therefore hold
+absolute paths of the machine on which the check ran (the repository, the session's scratch workspace, the review
+directory, the toolchain directory): 25 of its 89 files as staged in a trial of 2026-12-10 — the six of `configs/`,
+ten of `logs/`, `manifests/tools.sha256`, five of `scripts/` and three of `step_outputs/`. They are kept as the run
+wrote them. The session's privacy counts (the names of the author's untracked files and entries, the subagent's
+agent id, strings shaped like an e-mail address, pasted-content tags) were taken on that trial tree: none of the
+six classes occurs (`../orchestrator_checks/privacy_counts_nanoda_trial_output.txt`); an absolute path is not one
+of those classes. All are pinned against the manifests
 COMMITTED in this repository (`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/`):
 lean4export `17da1e16…`, nanoda_bin `44ec7b3f…`, the pinned `lean` `1b370cfc…`, the comparator (the review
 directory's `scripts/Compare.lean`, `63a85ba0…`; pinned by digest, not placed here), the three control fixtures;
