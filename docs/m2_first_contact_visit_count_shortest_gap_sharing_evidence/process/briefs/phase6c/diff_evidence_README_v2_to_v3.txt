--- evidence_README_v2.md
+++ evidence_README_v3.md
@@ -87,8 +87,9 @@
 of record, the 186 source files of that check's isolated snapshot were byte-identical to the working tree
 (`nanoda/step_outputs/extra_root_and_source_checks_on_record_output.txt`). The two modules and the five driver files
 were frozen before the runs of record (their digests are in `process/briefs/brief_phase3.md`) and re-hashed by the
-session after the runs (18:23:24), after the subagent's Phase 4 (19:22:35) and after its Phase 5 (19:56:24):
-unchanged each time (`process/orchestrator_clock.txt`; `process/briefs/brief_phase4.md` states the first result);
+session after the runs (18:23:24), after the subagent's Phase 4 (19:22:35), after its Phase 5 (19:56:24) and after
+its Phase 6b (21:00:50): unchanged each time (`process/orchestrator_clock.txt`; `process/briefs/brief_phase4.md`
+states the first result);
 `MANIFEST.sha256` gives their digests as placed. The snapshot is listed with hashes in
 `nanoda/manifests/snapshot.sha256`; its export (27,440,370 bytes, sha256
 `5b47d0827130c26d2957cca4f40ea53c2718054e6320cf6bb4e133a24e937831`) is not committed, and its hash is in
@@ -327,8 +328,12 @@
   them a descriptive phrase for the header comments and docstrings (section D4 of the Phase 2 brief); for the
   module docstrings, one sentence of the first brief that was inaccurate (item 5 of `process/my_failures.txt`), the
   text of the two corrections of Phase 1b and proposals for the three of Phase 1c
-  (`process/messages_to_subagent.txt`); and, for the report, its findings on the first version, some of which
-  propose a wording (`process/briefs/phase5/session_review_of_main_text_v1.txt`). Its Lean files are the statement
+  (`process/messages_to_subagent.txt`); and, for the report, its ten section headings and twelve subsection
+  headings, their order and what each section had to contain (`process/briefs/brief_phase4.md`), the session's
+  findings on the first version, some of which propose a wording
+  (`process/briefs/phase5/session_review_of_main_text_v1.txt`), and the limits of the third and fourth versions
+  (`process/briefs/phase6b/brief_fcv_phase6b.md`, `process/briefs/phase6c/brief_fcv_phase6c.md`), among them a
+  statement on the report's own versions that the session asked for. The session's Lean files are the statement
   checks of item 8 and the helper programs of the nanoda check (`nanoda/scripts/`). It
   checked no proof of an inherited theorem by reading it (its nanoda check re-checks mechanically those on which
   the 64 roots depend, item 9). It did read inherited sources that hold proofs: before it fixed the statements it
@@ -387,13 +392,14 @@
   before the placement, `no_eval_check_before_placement_output.txt`); the session's checks of the report as placed
   (`cite_check_output.txt` for its tagged quotations, `decl_cite_check_output.txt` for its declaration citations,
   `main_text_check_output.txt` for its text against the run of record and the session's figures; the files of
-  these names that end in `_v<n>.txt` are the same checks of earlier versions); the checks of the subagent's
+  these names that end in `_v1.txt`, `_v2.txt` and `_v3.txt` are the same checks run on the report's first three
+  versions); the checks of the subagent's
   staging trees (`check_subagent_stage_*_output.txt`); and the checks of the paths that this README and
   `nanoda/README.md` name (`readme_paths_check_output.txt`, `readme_paths_check_nanoda_output.txt`). The scripts
   that made these outputs are in this folder or in `process/`; the state-check script is not placed (last
   section).
 - **`process/`** holds how the work went:
-  the briefs with their input files (`briefs/`; among the inputs are the session's figures and their two addenda,
+  the briefs with their input files (`briefs/`; among the inputs are the session's figures and their addenda,
   its review of the report's first version and the versions of this README, of `nanoda/README.md` and of the commit
   message that the subagent read), the session's messages to the subagent (`messages_to_subagent.txt`), the bodies
   of the subagent's hand-backs, taken by script from the session's record (`subagent_handback_phase*.txt`), the
@@ -414,12 +420,14 @@
   compilations, conformance, inventory and scan repeated), the driver's development (`driver_development/`: the
   generator, the replacement list, the differences against the model, the development run), the controls
   (`controls/`), the freshness listings, comparisons and state checks of its runs of record (`runs_of_record/`),
-  what it prepared for its staging in Phases 4 and 5 (`phase4/`, `phase5/`: its two staging scripts, its summary of
-  the controls table, and listings and digests of its preflight and state checks), and under `report/` how the
-  report was built: thirteen files, among them the generator, the template of the second version, the claims
-  script and list, the quotation, citation and word-count checks on the second version, the report's first version
-  and the changes from it to the second. Its readings of the session's texts are not files: they are text of its
-  hand-backs, from Phase 5 on (`process/subagent_handback_phase5.txt`).
+  the files of its Phases 4 and 5 and of its Phases 6 to 6c (`phase4/`, `phase5/`, `phase6/`: its four staging
+  scripts, a listing of the top level of its scratch folder, its summary of the controls table, its check of its
+  second staging tree, and the digests of its preflight and state checks), and under `report/` how the report was
+  built: the generator and its snapshot of values, the template of the fourth version with the scripts that made
+  the third and fourth templates, the claims script and list, the quotation, citation and word-count checks on the
+  fourth version, the report's first three versions and the changes from each version to the next. Its readings of
+  the session's texts are not files: they are text of its hand-backs, from Phase 5 on
+  (`process/subagent_handback_phase5.txt`, `process/subagent_handback_phase6.txt`).
 
 ## What the checks show, and their limits
 
@@ -513,29 +521,35 @@
 
 ## Failures and deviations, by party
 
-- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 5
+- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 6b
   (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement; in
-  Phase 5 these audits count none of the following): four
+  Phase 5 these audits count none of the following): five
   messages with more than one tool call (one in Phase 1 with two Edit calls on a scratch version of the count
   module; three in Phase 4, one with two read-only Bash calls and two with two Edit calls each on its scratch
-  template of the report); two error-flagged tool results (16:45:43 in Phase 1, a Bash command that ran several
+  template of the report; one in Phase 6b with three Read calls on the report's second version); two
+  error-flagged tool results (16:45:43 in Phase 1, a Bash command that ran several
   single-file searches and ended with exit status 1, by its log because the last search found nothing; 17:29:24 in
   Phase 1c, an Edit that the harness rejected because the file had not been read first, repeated after a Read);
-  ten commands that name a repository path in relative form (in Phase 3 the launch of the verifier, whose
+  twelve commands that name a repository path in relative form (in Phase 3 the launch of the verifier, whose
   destination the brief prescribed relative to the checkout, and the five launches of the focused drivers, where
-  the brief allowed the scripts' documented form; and four that only append log text, one in Phase 1, one in Phase
-  2 and two in Phase 3); one `python3 --version` without `-I` in Phase 2, which runs no script; no command without
-  the leading `cd`, none with a second `cd`, no git mutation, no network command, no `rm`; one compaction of its
-  context, in Phase 3 (the mark in its record is stamped 17:59:30, between its launch of the verifier's run and
-  that run's completion notice). Its six Edit calls outside its scratch folder are on the two module files it was
+  the brief allowed the scripts' documented form; and six that only append log text, one in Phase 1, one in Phase
+  2, two in Phase 3 and two in Phase 6); one `python3 --version` without `-I` in Phase 2, which runs no script; no
+  command without the leading `cd`, none with a second `cd`, no git mutation, no network command, no `rm`; two
+  compactions of its context, in Phase 3 (the mark in its record is stamped 17:59:30, between its launch of the
+  verifier's run and that run's completion notice) and in Phase 6 (the mark is stamped 20:08:26). Its six Edit
+  calls outside its scratch folder are on the two module files it was
   to write (the docstring changes of Phases 1b and 1c; one of the six is the rejected Edit). Its own logs under
   `subagent/logs/` list its breaches, failed commands and corrections, among them some that these audits do not
   count: a failed first compile attempt and a failed first conformance run in Phase 1, a loop of `diff` commands
   that failed in Phase 2 without an error flag, a Bash command sent before a completion notice in Phase 1b, and
-  corrections of times and counts in its own logs and hand-backs. They list the same four messages with more than
+  corrections of times and counts in its own logs and hand-backs. They list the same five messages with more than
   one tool call. They count the relative forms by another rule; section 9 of the report gives both counts as they
-  stood when it was written. Each placed copy of its logs is closed by a line that gives the time at which it
-  ends; what it logged after that is in its hand-backs.
+  stood when it was written. The report's second version held three errors that the subagent found itself in
+  Phase 6, one of them material (a sentence that could be read as saying that the fifth count theorem proves that
+  no such cell or pair exists); its re-reading in Phase 6b corrected six further inaccuracies; and the third
+  version did not yet list the Phase 6b message with three Read calls, which the subagent found after it had
+  generated that version. The report as placed is its fourth version. Each placed copy of its logs is closed by a
+  line that gives the time at which it ends; what it logged after that is in its hand-backs.
 - **The session**: `process/my_failures.txt` lists its own failures, slips and corrections in order. Among them:
   the first brief prescribed for a module docstring an inaccurate sentence (that of the two short-gap consequences
   only the one at `v = u + ρ + 4` was new), which the subagent wrote as prescribed and corrected in Phase 1b on the
@@ -550,11 +564,15 @@
   docstring changes where there were two), and the report's first version took two of them over; several of its
   own tools missed something at their first run and were patched, the first versions kept (the audit tool, the
   listing of its own processes, the extraction of hand-backs, the listing of its displays of inherited sources);
-  one of its commands held a second `cd`; it wrote four clock times into a note of its own before the output that
-  gives them was displayed, and a count into its clock from memory (fifteen for thirteen), each corrected in its
-  next command; one display in its own tool output showed ten characters of the subagent's harness identifier; and
-  the first versions of this README, of `nanoda/README.md` and of the commit message held the inaccuracies that the
-  subagent's reading found, two of them material (`process/session_decisions_on_readings.txt`).
+  two of its commands held a second `cd` (those that made the inputs folders of Phases 4 and 6 read-only); it
+  wrote four clock times into a note of its own before the output that gives them was displayed, and a count into
+  its clock from memory (fifteen for thirteen), each corrected in its next command; one display in its own tool
+  output showed ten characters of the subagent's harness identifier; the versions of this README, of
+  `nanoda/README.md` and of the commit message that the subagent read in Phase 5 (the first, the second and the
+  first) held the thirteen inaccuracies that its reading found, two of them material, and the second versions of
+  this README and of the commit message, which it read in Phase 6, held nine more, all minor
+  (`process/session_decisions_on_readings.txt`); and the session's reading of the report's second version found
+  nothing, where the subagent then reported three errors in that version itself (the paragraph above).
 - **Decisions of the session that the commission's text does not settle:** the two modules in one new sibling
   directory and the names of the eight theorems; eight public theorems (item 1 of the section above); S(y) without a
   definition; that the gap theorems keep the hypothesis `u < v`; the generated auxiliaries whose names are not
@@ -577,8 +595,10 @@
 filters the author's untracked entries, and its three baseline lists (the tracked list can be rebuilt from the
 parent commit; the digest of the private list is in `orchestrator_checks/untracked_list_digest.txt`); the names of
 the author's untracked files. Of the subagent's scratch files, those that `process/subagent_staging/left_out.txt`
-lists, each with its reason. Among them: its status outputs, which name untracked files of the author; the inputs
-of its controls and the files of the development destination (digest listings stand for them); the full listings
-of its five `shasum -c` runs (summaries stand for them); its copies of the baseline blobs; the tries, the
-superseded templates and the first version's checks of the report; the script and the outputs of its check of the
-file names in the session's texts; and its first staging tree.
+lists, each with its reason; that list is of its scratch folder as it stood at its last staging, and what it made
+after that (its later checks) is neither placed nor listed: its hand-backs say what those checks showed (the
+hand-backs up to the placement are under `process/`). Among the files listed: its status outputs, which name
+untracked files of the author; the inputs of its controls and the files of the development destination (digest
+listings stand for them); the full listings of its five `shasum -c` runs (summaries stand for them); its copies of
+the baseline blobs; the tries, the superseded templates and the checks of the report's earlier versions; the
+scripts and the outputs of its checks of the session's texts; and its earlier staging trees.
