--- /private/tmp/claude-501/s/287161708042/scratchpad/lrs_inputs_phase6/evidence_README_v2.md	2026-12-06 15:39:01
+++ /private/tmp/claude-501/s/287161708042/scratchpad/lrs_inputs_phase6b/evidence_README_v3.md	2026-12-06 16:02:06
@@ -128,6 +128,9 @@
    auxiliary that Lean generated (`topRight_cell_not_connected_lower_support._proof_1_1`), all defined by
    `TopRightCell`; only `propext`, `Classical.choice` and `Quot.sound` occur as axiom dependencies; the captured
    signatures equal `scripts/plateau_lower_row_separation/expected_theorem_statements.txt` byte for byte.
+   By modification times the three focused runs of items 2 to 4 wrote no file in the repository outside `.git`
+   (none outside `.git` and `.lake`, none under `.lake`); the check does not look inside `.git`
+   (`orchestrator_checks/record_run_writes_check_output_runs2to4.txt`).
 5. **The session's statement checks.** `orchestrator_checks/targets_fixed.lean.txt` (the two propositions, fixed
    before the first brief) and `orchestrator_checks/conform_orch.lean.txt`, each elaborated once with
    `nice -n 19 lake env lean <file>` (11:48:48 to 11:48:51 and 12:17:14 to 12:17:18, both exit 0). The second holds
@@ -229,12 +232,13 @@
   (`phase1/`), its first text on the paper parts, written before it saw the session's note, with its drafts and its
   quotation check (`phase1b_paper/`), the driver's development (`driver_development/`: the generator, the
   replacement list, the differences against the model, the development run), the controls (`controls/`), the tables
-  and notes of its four runs (`runs_of_record/`), its staging scripts and the digests of its state checks
-  (`phase4/`, `phase5/` and later phases; `phase5/` also holds its check of the file names in the session's texts),
-  and under `report/` how the report was built (the assembler and its template, the claims list, the quotation and
-  word-count checks, the first version, which the session's review cites by line, and the differences between
-  versions). In three places a file whose name ends in `_summary.txt` stands for the full listing of one of its
-  `shasum -c` runs over the tracked list, which is not placed.
+  and notes of its four runs (`runs_of_record/`), across `phase4/` and the folders of the later phases its staging
+  scripts, the digests of its state checks and, from `phase5/` on, its checks of the file names in the session's
+  texts, and under `report/` how the report was built (the assembler and the last version's template, the claims
+  script and list, the quotation and word-count checks, the earlier versions that the session's reviews cite by
+  line, the differences between versions, and its comparison of sections 5 and 6 between versions). In three places
+  a file whose name ends in `_summary.txt` stands for the full listing of one of its `shasum -c` runs over the
+  tracked list, which is not placed.
 
 ## What the checks show, and their limits
 
@@ -301,9 +305,11 @@
    those test that each quoted clause stands in the named line, not that a deduction is right. Beyond them the
    folder holds readings by the two parties, which are not proofs: the session's own note on these parts
    (`orchestrator_checks/session_note_lrs.md`), its findings on the subagent's first text
-   (`orchestrator_checks/findings_on_paper_v1.md`), its review of the report's first version
-   (`process/briefs/phase5/session_review_of_main_text_v1.txt`) and the subagent's findings on the session's note
-   (`process/subagent_handback_phase4_stop.txt`).
+   (`orchestrator_checks/findings_on_paper_v1.md`), its reviews of the report's first, second and third versions
+   (`process/briefs/phase5/session_review_of_main_text_v1.txt`,
+   `process/briefs/phase6/session_review_of_main_text_v2.txt`, which reads the new sentence of the report's 6.2
+   against the parent audit, and `process/briefs/phase6b/session_review_of_main_text_v3.txt`) and the subagent's
+   findings on the session's note (`process/subagent_handback_phase4_stop.txt`).
 
 ## Failures and deviations, by party
 
