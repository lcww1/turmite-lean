--- evidence_README_v1.md
+++ evidence_README_v2.md
@@ -42,9 +42,12 @@
   curve of the lap r + 2.
 - `topRight_cell_onGamma_succ_xor_succ_succ`: `⟨c, Side.south⟩` lies on exactly one of these two origin curves.
 
-No statement has a hypothesis on the +2 slide, on a history label, on an exchange on a curve or a preselected
-sharing contact, and none has a lower bound or a parity hypothesis on ρ. The statements as Lean printed them are in
-`focused/plateau_first_contact_visit_count_theorem_statements.txt`.
+No statement of the eight has a hypothesis on the +2 slide or on a history label, and none has a lower bound or a
+parity hypothesis on ρ. The three shortest-gap statements have no hypothesis on an exchange on the curve of
+`⟨c, Side.south⟩` and none on a preselected sharing contact: `y` and `b` in Shares are bound by its two existential
+quantifiers. An exchange occurs in the count theorems only: as the two cases of the second, as a hypothesis of the
+third and of the fifth (the lap r does not exchange the prescribed cell `y`) and as the conclusion of the fourth.
+The statements as Lean printed them are in `focused/plateau_first_contact_visit_count_theorem_statements.txt`.
 
 All eight theorems are CONDITIONAL: they say nothing about whether a pair of returns with their hypotheses exists,
 and the three of `ShortestGap.lean` do not say which of the two alternatives holds. In the commission's words:
@@ -84,16 +87,18 @@
 of record, the 186 source files of that check's isolated snapshot were byte-identical to the working tree
 (`nanoda/step_outputs/extra_root_and_source_checks_on_record_output.txt`). The two modules and the five driver files
 were frozen before the runs of record (their digests are in `process/briefs/brief_phase3.md`) and re-hashed by the
-session after the runs (18:23:24) and after the subagent's Phase 4
-(19:22:35): unchanged each time (`process/orchestrator_clock.txt`;
-`process/briefs/brief_phase4.md` states the first result). The snapshot is listed with hashes in
+session after the runs (18:23:24), after the subagent's Phase 4 (19:22:35) and after its Phase 5 (19:56:24):
+unchanged each time (`process/orchestrator_clock.txt`; `process/briefs/brief_phase4.md` states the first result);
+`MANIFEST.sha256` gives their digests as placed. The snapshot is listed with hashes in
 `nanoda/manifests/snapshot.sha256`; its export (27,440,370 bytes, sha256
 `5b47d0827130c26d2957cca4f40ea53c2718054e6320cf6bb4e133a24e937831`) is not committed, and its hash is in
 `nanoda/manifests/exports_and_fixtures.sha256`.
 
 ## Commands and results
 
-Item 1 was run in a disposable checkout (below); items 2 to 8 were run from the repository root; the nanoda check of
+Item 1 ran on a disposable checkout (below): its command was started from the repository root with the path of the
+checkout's copy of the script, and the script changes into the tree in which it lies (line 143 of
+`scripts/verify_parity.sh`). Items 2 to 8 were run from the repository root; the nanoda check of
 item 9 ran on its isolated snapshot in a scratch folder (`nanoda/README.md`). All ran on the M2. Each command of
 items 1 to 8 was started under `nice -n 19`; the scripts of item 9 start each Lean, exporter and nanoda process under
 `nice -n 19` (`nanoda/scripts/common.py`, `nanoda/scripts/s02_build.py`). No two of these commands ran at the same
@@ -118,8 +123,13 @@
 the message of its Phase 2 (17:37:28), and after its hand-back of Phase 3 (18:12:38), before the message of its
 Phase 4 (18:26:06).
 
-Where a path is written `<scratch>`, the run's destination or capture file lay in a scratch folder outside the
-repository, and byte copies are placed here. The commission:
+`<scratch>` stands for the session's scratch directory, which lies outside the repository; byte copies of the
+runs' outputs and captures are placed in this folder. Items 1 to 7 show the command proper. Each was submitted as
+ONE line of the form `cd <repository> && date -u > <start file> && <the command shown> > <capture file> 2>&1; echo
+"exit $?" > <end file>; date -u >> <end file>`, with the three files in the subagent's scratch folder. The seven
+lines as submitted are in `orchestrator_checks/runs_of_record_commands_output.txt`; the start and end files and
+the captures are placed in the `*_run/` folders that the items name (the verifier's capture beside this README),
+and the times in the items are those of the start and end files. The commission:
 "Run the five inherited drivers serially in fresh destinations outside all archives."
 "For scripts/verify_parity.sh use a fresh ordinary directory under docs/ in a disposable checkout, with a name that does not end in _evidence."
 "Compare first, then copy the results into the new milestone evidence."
@@ -141,8 +151,9 @@
 
 **In none of the runs of items 1 to 7 did Lake compile anything.** Every Lake job in them was a replay of build
 products that existed before the runs: by modification times no file under `.lake` was written during any of them,
-in the repository or in the checkout, and the newest file under `.lake` is of 17:30:28, the subagent's last module
-build (`orchestrator_checks/record_run_writes_check_output_*.txt`; in the verifier's captured output 32 Lake job
+in the repository or in the checkout, and in each of the two trees the newest file under `.lake` is of 17:30:28,
+the time of the subagent's last module build (the checkout's build directory is a copy that kept the files'
+times; `orchestrator_checks/record_run_writes_check_output_*.txt`; in the verifier's captured output 32 Lake job
 lines say `Replayed` and none says `Built`). The compilations inside these runs are the scripts' own
 `lake env lean` calls, which check a file and write no compiled file. The two new modules were compiled from their
 final bytes by the subagent's last module builds (the source files are of 17:29:40 and 17:29:20, the compiled
@@ -158,9 +169,11 @@
    (98,805 bytes, 1,182 lines). All fourteen are byte-identical to the same-named files at the root of
    `docs/m2_south_support_side_shared_base_curve_evidence/` as blobs of the parent commit, and the captured output
    equals that folder's `verify_parity_output.txt` (`orchestrator_checks/outputs_identity_check_output.txt`;
-   the subagent's own comparisons, made before the
-   session's, are `subagent/runs_of_record/p3_table_fourteen.txt` and, for items 2 to 6, the five other `p3_table_*.txt`
-   files beside it). In the checkout the run also rewrote six tracked `scripts/*/TheoremStatements.lean`
+   the subagent's own comparisons, made before the session's, are `subagent/runs_of_record/p3_table_fourteen.txt`
+   and, beside it, for items 2 to 5 the tables `p3_table_f23.txt`, `p3_table_trc.txt`, `p3_table_lrs.txt` and
+   `p3_table_sss.txt`, each against the baseline blobs; `p3_table_fcv.txt` beside them compares the outputs of
+   item 6 with those of the driver's development run). In the checkout the run also rewrote six tracked
+   `scripts/*/TheoremStatements.lean`
    files with unchanged bytes; by modification times it wrote no other file there outside `.git` and `.lake`, none
    under `.lake`, and no file in the repository; the check does not look inside `.git`
    (`orchestrator_checks/record_run_writes_check_output_run1_checkout.txt` and `…_run1_repository.txt`). After the
@@ -171,20 +184,21 @@
    the repository's build directory as copied.
 2. **The F2/F3 focused driver, once** (the subagent's run, 18:04:25 to 18:04:39, exit 0, last line
    `verify_plateau_slide_failure: PASS`):
-   `EVIDENCE=<scratch>/focused_f2_f3 nice -n 19 sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`.
+   `EVIDENCE=<scratch>/fcv_record/focused_f2_f3 nice -n 19 sh
+   scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` (one line).
    Its five outputs are placed in `focused_f2_f3/`, its captured output and its start and end files in
    `focused_f2_f3_run/`. All five are byte-identical to the same-named files of
    `docs/m2_south_support_side_shared_base_curve_evidence/focused_f2_f3/` as blobs of the parent commit.
 3. **The top-right-cell focused driver, once** (the subagent's run, 18:05:05 to 18:05:17, exit 0, last line
    `verify_plateau_top_right_cell: PASS`):
-   `EVIDENCE=<scratch>/focused_top_right_cell nice -n 19 sh
+   `EVIDENCE=<scratch>/fcv_record/focused_top_right_cell nice -n 19 sh
    scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` (one line).
    Its five outputs are placed in `focused_top_right_cell/`, its captured output and its start and end files in
    `focused_top_right_cell_run/`. All five are byte-identical to the same-named files of
    `docs/m2_south_support_side_shared_base_curve_evidence/focused_top_right_cell/` as blobs of the parent commit.
 4. **The lower-row-separation focused driver, once** (the subagent's run, 18:05:37 to 18:05:46, exit 0, last line
    `verify_plateau_lower_row_separation: PASS`):
-   `EVIDENCE=<scratch>/focused_lower_row_separation nice -n 19 sh
+   `EVIDENCE=<scratch>/fcv_record/focused_lower_row_separation nice -n 19 sh
    scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh` (one line).
    Its five outputs are placed in `focused_lower_row_separation/`, its captured output and its start and end files
    in `focused_lower_row_separation_run/`. All five are byte-identical to the same-named files of
@@ -192,14 +206,14 @@
    commit.
 5. **The south-support-side focused driver, once** (the subagent's run, 18:06:06 to 18:06:14, exit 0, last line
    `verify_plateau_south_support_side: PASS`):
-   `EVIDENCE=<scratch>/focused_south_support_side nice -n 19 sh
+   `EVIDENCE=<scratch>/fcv_record/focused_south_support_side nice -n 19 sh
    scripts/plateau_south_support_side/verify_plateau_south_support_side.sh` (one line).
    Its five outputs are placed in `focused_south_support_side/`, its captured output and its start and end files in
    `focused_south_support_side_run/`. All five are byte-identical to the same-named files of
    `docs/m2_south_support_side_shared_base_curve_evidence/focused/` as blobs of the parent commit.
 6. **The new focused driver, once** (the subagent's run, 18:06:34 to 18:06:42, exit 0, last line
    `verify_plateau_first_contact_visit_count: PASS`):
-   `EVIDENCE=<scratch>/focused_first_contact_visit_count nice -n 19 sh
+   `EVIDENCE=<scratch>/fcv_record/focused_first_contact_visit_count nice -n 19 sh
    scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh` (one line).
    Its five outputs — the new theorems' checks, recorded apart from the inherited ones — are the toolchain record,
    the kernel dependency audit of every constant that the two new modules define (the transcript), the identity
@@ -284,7 +298,11 @@
 after the change of two docstring passages of `VisitCount.lean`, again the two module builds (17:20:27 to 17:20:31
 and 17:21:12 to 17:21:13) and the two compilations (17:21:08; 17:21:29 to 17:21:30); in Phase 1c, after the change
 of three further docstring passages, again a module build and a compilation of each module (two commands, 17:30:14
-to 17:30:18 and 17:30:27 to 17:30:29). These last builds wrote the compiled files that every later run replayed. The
+to 17:30:18 and 17:30:27 to 17:30:29). The times of this paragraph are the record's stamps of the calls and of
+their results, from the session's listing (`orchestrator_checks/subagent_process_commands_output.txt`); the
+subagent's own clock, which its commands wrote as they ran, reads a second later for two of the starts (17:20:28
+and 17:30:28, the times that the report gives). These last builds wrote the compiled files that every later run
+replayed. The
 repository's root file `TurmiteLean.lean` has no occurrence of `Highways` (the session's count), and the default
 target of the Lake file is `TurmiteLean`. What compiles the two new modules is therefore the explicit module
 builds, the explicit compilations, the focused driver and the session's fresh build of the nanoda check.
@@ -303,9 +321,15 @@
 - **The orchestrating session** fixed the eight statements before the first brief, wrote the briefs, read the two
   modules in full and the driver as a difference against its model, ran its own checks (above and below), created
   the branch, placed the verbatim record, made the disposable checkout, wrote this README, `nanoda/README.md`, the
-  manifest and the commit message, and placed the files of this folder. It wrote no part of the modules, of the
-  driver or of the report; its Lean files are the statement checks of item 8 and the helper programs of the nanoda
-  check (`nanoda/scripts/`), and its findings on the report's versions are among the inputs of the briefs. It
+  manifest and the commit message, and placed the files of this folder. It wrote no file of the modules, of the
+  driver or of the report, but its briefs and messages prescribed or proposed some of their wording: the eight
+  statements and their names (the first brief); for the driver, the permitted differences from its model, among
+  them a descriptive phrase for the header comments and docstrings (section D4 of the Phase 2 brief); for the
+  module docstrings, one sentence of the first brief that was inaccurate (item 5 of `process/my_failures.txt`), the
+  text of the two corrections of Phase 1b and proposals for the three of Phase 1c
+  (`process/messages_to_subagent.txt`); and, for the report, its findings on the first version, some of which
+  propose a wording (`process/briefs/phase5/session_review_of_main_text_v1.txt`). Its Lean files are the statement
+  checks of item 8 and the helper programs of the nanoda check (`nanoda/scripts/`). It
   checked no proof of an inherited theorem by reading it (its nanoda check re-checks mechanically those on which
   the 64 roots depend, item 9). It did read inherited sources that hold proofs: before it fixed the statements it
   read three inherited library files in full (`TurmiteLean/Parity/Lap.lean`,
@@ -369,7 +393,7 @@
   that made these outputs are in this folder or in `process/`; the state-check script is not placed (last
   section).
 - **`process/`** holds how the work went:
-  the briefs with their input files (`briefs/`; among the inputs are the session's figures and their addendum,
+  the briefs with their input files (`briefs/`; among the inputs are the session's figures and their two addenda,
   its review of the report's first version and the versions of this README, of `nanoda/README.md` and of the commit
   message that the subagent read), the session's messages to the subagent (`messages_to_subagent.txt`), the bodies
   of the subagent's hand-backs, taken by script from the session's record (`subagent_handback_phase*.txt`), the
@@ -390,9 +414,12 @@
   compilations, conformance, inventory and scan repeated), the driver's development (`driver_development/`: the
   generator, the replacement list, the differences against the model, the development run), the controls
   (`controls/`), the freshness listings, comparisons and state checks of its runs of record (`runs_of_record/`),
-  what it prepared for the report and for its staging in Phase 4 and after (`phase4/`, `phase5/`), and under
-  `report/` how the report was built and read (the generator and its template, the claims list, the quotation,
-  citation and word-count checks, the changes between versions and its readings of the session's texts).
+  what it prepared for its staging in Phases 4 and 5 (`phase4/`, `phase5/`: its two staging scripts, its summary of
+  the controls table, and listings and digests of its preflight and state checks), and under `report/` how the
+  report was built: thirteen files, among them the generator, the template of the second version, the claims
+  script and list, the quotation, citation and word-count checks on the second version, the report's first version
+  and the changes from it to the second. Its readings of the session's texts are not files: they are text of its
+  hand-backs, from Phase 5 on (`process/subagent_handback_phase5.txt`).
 
 ## What the checks show, and their limits
 
@@ -432,8 +459,9 @@
    scan passes a copy of `ShortestGap.lean` that also declares a public theorem with the first target's short name
    (case Y8).
    The subagent's controls (`subagent/controls/results.txt`, 60 rows: 46 runs of the checker, one on a genuine
-   copy of the development outputs and 45 on tampered copies; 12 scans of copies of module or driver files; 2 runs
-   of the shell driver with a destination it must refuse) behaved as required in 57 rows. The other 3 are report
+   copy of the development outputs and 45 on tampered copies; 12 scans, one of the repository's own two modules
+   and two driver files (C13) and 11 of copies of the two modules; 2 runs of the shell driver with a destination
+   it must refuse) behaved as required in 57 rows. The other 3 are report
    items, scans that pass: a copy of each module with a target made private (C17_scan_vc, C17_scan_sg; the checker
    refuses the outputs that lack that target's signature block, C17_check_vc and C17_check_sg) and a copy of
    `VisitCount.lean` to which a public theorem with a target name of the other module was added (C18).
@@ -449,8 +477,9 @@
 4. **Preservation.** The session hashed every tracked file of the parent commit (10,510 paths, among them its 826
    paths ending in `.lean`, every earlier report and every earlier evidence folder), the 9,778 tracked files of the
    114 inherited archive directories and the author's 1,514 untracked files before the work, and re-hashed all
-   three lists before the subagent's launch, after its Phases 1, 1c, 2, 3 and 4 and before the
-   placement: unchanged each time, with no status entry under the 114 directories
+   three lists before the subagent's launch, after each of its phases before the placement except Phase 1b (the
+   names of the output files give the phases) and before the placement: unchanged each time, with no status entry
+   under the 114 directories
    (`orchestrator_checks/check_before_launch_output.txt`, `orchestrator_checks/check_after_phase*_output.txt` and
    `orchestrator_checks/check_before_final_placement_output.txt`). The session did not single out the frozen M6
    files that the commission names: as far as they are tracked paths of the parent, they lie in the list of 10,510,
@@ -484,8 +513,9 @@
 
 ## Failures and deviations, by party
 
-- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 4
-  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement): four
+- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 5
+  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement; in
+  Phase 5 these audits count none of the following): four
   messages with more than one tool call (one in Phase 1 with two Edit calls on a scratch version of the count
   module; three in Phase 4, one with two read-only Bash calls and two with two Edit calls each on its scratch
   template of the report); two error-flagged tool results (16:45:43 in Phase 1, a Bash command that ran several
@@ -520,7 +550,11 @@
   docstring changes where there were two), and the report's first version took two of them over; several of its
   own tools missed something at their first run and were patched, the first versions kept (the audit tool, the
   listing of its own processes, the extraction of hand-backs, the listing of its displays of inherited sources);
-  and one of its commands held a second `cd`.
+  one of its commands held a second `cd`; it wrote four clock times into a note of its own before the output that
+  gives them was displayed, and a count into its clock from memory (fifteen for thirteen), each corrected in its
+  next command; one display in its own tool output showed ten characters of the subagent's harness identifier; and
+  the first versions of this README, of `nanoda/README.md` and of the commit message held the inaccuracies that the
+  subagent's reading found, two of them material (`process/session_decisions_on_readings.txt`).
 - **Decisions of the session that the commission's text does not settle:** the two modules in one new sibling
   directory and the names of the eight theorems; eight public theorems (item 1 of the section above); S(y) without a
   definition; that the gap theorems keep the hypothesis `u < v`; the generated auxiliaries whose names are not
@@ -543,8 +577,8 @@
 filters the author's untracked entries, and its three baseline lists (the tracked list can be rebuilt from the
 parent commit; the digest of the private list is in `orchestrator_checks/untracked_list_digest.txt`); the names of
 the author's untracked files. Of the subagent's scratch files, those that `process/subagent_staging/left_out.txt`
-lists, each with its reason. Among them: its
-status outputs, which name untracked files of the author; the inputs of its controls and the files of the
-development destination (digest listings stand for them); the full listings of its five `shasum -c` runs (summaries
-stand for them); its copies of the baseline blobs; the drafts and superseded templates of the report; and its
-earlier staging trees.
+lists, each with its reason. Among them: its status outputs, which name untracked files of the author; the inputs
+of its controls and the files of the development destination (digest listings stand for them); the full listings
+of its five `shasum -c` runs (summaries stand for them); its copies of the baseline blobs; the tries, the
+superseded templates and the first version's checks of the report; the script and the outputs of its check of the
+file names in the session's texts; and its first staging tree.
