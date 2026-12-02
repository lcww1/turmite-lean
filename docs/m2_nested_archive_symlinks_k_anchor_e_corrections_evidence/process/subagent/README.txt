README.txt -- the subagent's log files: a snapshot taken 2026-12-02 23:24:03 UTC (the clock of the staging script of
Phase P4, Step 3), the last file written to this tree before the privacy check. The logs go on in the subagent's
scratch folder after this time.

clock.txt      clock readings (date -u) at the steps of every phase
steps_log.txt  what each step did and displayed
conduct.txt    the commands before the log existed (P1 to P3), breaches (B), harness displays (D), the harness refusal
               (R1), the coordinator's decision (C1), the context compactions (CP1 in Phase P2, CP2 after the P2
               hand-back, CP3, CP4 and CP5 in Phase P3, CP6, CP7 and CP8 in Phase P4)
failures.txt   failures (F)
hdiutil_info_before.txt, hdiutil_info_after_r10.txt
               hdiutil info before the first control run and after r10
text/          every file of the subagent's text folder:
               - the report's first version as frozen in Phase P2 (main_text_v1.md), its second as frozen in Phase P3
                 (main_text_v2.md) and its third as frozen in Phase P4 (main_text_v3.md; the repository's report is
                 placed from it); changes_v1_v2.txt and changes_v2_v3.txt, every change numbered; diff_v1_v2_*.txt
                 and diff_v2_v3_*.txt, line diffs of v1 against v2 and of v2 against v3;
               - the checkers check_text_v1.py (outputs check_text_v1_c1.txt to _c8.txt; c1 was written by an
                 earlier version of the checker, revised after c1 and not kept: failures.txt, F6), check_text_v2.py
                 and check_text_v3.py (outputs check_text_v2_<label>.txt and check_text_v3_<label>.txt, each naming
                 the tree it checked: check_text_v3_final.txt was written by the staging script against this tree,
                 the others against an earlier staged tree or a trial build in the subagent's scratch; the runs e1
                 and e2 of check_text_v3.py found the text over its word limits: failures.txt, F16 and F17);
               - the first reading of the session's evidence README and commit message (review_of_session_texts.txt)
                 with its check scripts review_checks.py (its table had two wrong line numbers: failures.txt, F9),
                 review_checks_2.py (the named paths and the r10 records; its two runs under the label r3 wrote
                 nothing: failures.txt, F11 and F12) and review_checks_3.py (the reading's quotations), and their
                 outputs;
               - the second reading, of the session's third versions of those two texts
                 (review_of_session_texts_v3.txt), with the line diffs of the session's second and third versions
                 (diff_session_README_v2_v3.txt, diff_session_message_v2_v3.txt), the read-only git displays it
                 cites (review_git_p4.txt, review_git_p4b.txt), its check scripts review_checks_4.py (the README's
                 named paths, the r9 and r10 invocation records, file modes, blob ids, cited lines) and
                 review_checks_5.py (the reading's quotations and counts; its run q1 found one wrong line number,
                 and a line break that made its count of the C items 6: failures.txt, F20), and their outputs

The command lines of the control runs and of the production run are in ../../guard/controls/commands_run.txt.
Not staged, of the subagent's scratch folder (its logs are staged as this snapshot): its private folder; images,
mount points and replicas; of the smoke run r9's out/ folder all but summary.txt and invocation.txt (its per-case
logs guard_log.txt and results.jsonl, its diskutil records and script_used.py); three input checks of Phase 1
(open_listing.txt, open_hashes_step1.txt, record_tail39.txt); two working files of the paper phase
(lean_files_abs.txt, search1.txt); byte copies of three staged run files in run/packaged/ (start.txt, end.txt,
focused_run_output.txt); the staging scripts with their trial builds, maps, outputs and privacy checks.
