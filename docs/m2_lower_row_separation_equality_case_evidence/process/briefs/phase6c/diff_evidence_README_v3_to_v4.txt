--- evidence_README_v3.md
+++ evidence_README_v4.md
@@ -137,9 +137,10 @@
    eight `example`s, all accepted: the two fixed propositions closed verbatim by the two theorems; the commission's
    WHOLE contract in the commission's notation (`TopRight`, `t`, `F`, `T`, `δ` as local abbreviations), closed by
    the existing `topRight_cell_ne_first_contact` and the new theorem for the same cell; that contract at ρ = 4; the
-   contract with `4 ≤ ρ` and `¬ BlankReturnDataEq (u + 2) (v + 2)` as further hypotheses, neither used; the boundary
-   rows `c.2 = 0` and `y.2 = -1`; the support side from `SinglePass`; and the two new theorems together. To re-run
-   one of them, copy the `.lean.txt` file to a name ending in `.lean` outside `docs/` and elaborate it.
+   contract with `4 ≤ ρ` and `¬ BlankReturnDataEq (u + 2) (v + 2)` as further hypotheses, neither used; the
+   separation at the boundary rows `c.2 = 0` and `y.2 = -1`, closed by the first new theorem alone; the support
+   side from `SinglePass`; and the two new theorems together. To re-run one of them, copy the `.lean.txt` file to a
+   name ending in `.lean` outside `docs/` and elaborate it.
    The subagent's own conformance file (seven `example`s under the labels (i) to (v); elaborated 12:08:12 to
    12:08:15, exit 0, by its steps log) and its output are `subagent/phase1/conform.lean.txt` and `conform_out.txt`.
 6. **The session's exporter and nanoda check** (12:18:33 to 12:21:21; commands and scripts in `nanoda/`):
@@ -233,12 +234,13 @@
   quotation check (`phase1b_paper/`), the driver's development (`driver_development/`: the generator, the
   replacement list, the differences against the model, the development run), the controls (`controls/`), the tables
   and notes of its four runs (`runs_of_record/`), across `phase4/` and the folders of the later phases its staging
-  scripts, the digests of its state checks and, from `phase5/` on, its checks of the file names in the session's
-  texts, and under `report/` how the report was built (the assembler and the last version's template, the claims
-  script and list, the quotation and word-count checks, the earlier versions that the session's reviews cite by
-  line, the differences between versions, and its comparison of sections 5 and 6 between versions). In three places
-  a file whose name ends in `_summary.txt` stands for the full listing of one of its `shasum -c` runs over the
-  tracked list, which is not placed.
+  scripts, the digests of its state checks, from `phase5/` on its checks of the file names in the session's texts
+  and, in `phase6b/`, its differences between the second and third versions of two of the session's texts (this
+  README and the commit message), and under `report/` how the report was built (the assembler and the last
+  version's template, the claims script and list, the quotation and word-count checks, the earlier versions that
+  the session's reviews cite by line, the differences between versions, and its comparison of sections 5 and 6 of
+  the second and third versions). In three places a file whose name ends in `_summary.txt` stands for the full
+  listing of one of its `shasum -c` runs over the tracked list, which is not placed.
 
 ## What the checks show, and their limits
 
@@ -302,14 +304,19 @@
    milestone cites and does not re-derive; the report states under which hypotheses that premise was written.
    The only mechanical checks of those paper steps in this folder are the quotation checks
    (`orchestrator_checks/cite_check_output.txt`, the session's, and the subagent's own under `subagent/report/`):
-   those test that each quoted clause stands in the named line, not that a deduction is right. Beyond them the
-   folder holds readings by the two parties, which are not proofs: the session's own note on these parts
+   those test that each quoted clause stands in the named line, not that a deduction is right. Two further
+   mechanical checks read no step: they show only that the text of sections 5 and 6 did not change from the
+   report's second version on. They are the subagent's comparison of those sections in the second and third
+   versions and its difference between the third and fourth versions (under `subagent/report/`), and the digests
+   of the session's own extracts (`process/briefs/phase6b/session_review_of_main_text_v3.txt` for the second and
+   third versions, item S'' of `process/briefs/phase6c/session_figures_addendum_4.txt` for the fourth). Beyond
+   these the folder holds readings by the two parties, which are not proofs: the session's own note on these parts
    (`orchestrator_checks/session_note_lrs.md`), its findings on the subagent's first text
-   (`orchestrator_checks/findings_on_paper_v1.md`), its reviews of the report's first, second and third versions
-   (`process/briefs/phase5/session_review_of_main_text_v1.txt`,
+   (`orchestrator_checks/findings_on_paper_v1.md`), its reviews of the report's first and second versions
+   (`process/briefs/phase5/session_review_of_main_text_v1.txt` and
    `process/briefs/phase6/session_review_of_main_text_v2.txt`, which reads the new sentence of the report's 6.2
-   against the parent audit, and `process/briefs/phase6b/session_review_of_main_text_v3.txt`) and the subagent's
-   findings on the session's note (`process/subagent_handback_phase4_stop.txt`).
+   against the parent audit) and the subagent's findings on the session's note
+   (`process/subagent_handback_phase4_stop.txt`).
 
 ## Failures and deviations, by party
 
